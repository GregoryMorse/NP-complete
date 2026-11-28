"""Fail-closed operating-system memory limits for standalone experiments."""
import os

_job = None
_kernel = None
_info_type = None


def limit_memory(megabytes=2000):
    """Limit this worker (and its descendants on Windows) in decimal MB.

    Call in a standalone CLI worker, never in the host application's process.
    Failure to establish an OS limit aborts the experiment.
    """
    global _job, _kernel, _info_type
    if type(megabytes) is not int or not 32 <= megabytes <= 2000:
        raise ValueError('memory budget must be 32 through 2000 decimal MB')
    ceiling = megabytes * 1_000_000
    if os.name != 'nt':
        import resource
        _, hard = resource.getrlimit(resource.RLIMIT_AS)
        if hard != resource.RLIM_INFINITY:
            ceiling = min(ceiling, hard)
        resource.setrlimit(resource.RLIMIT_AS, (ceiling, ceiling))
        return dict(kind='RLIMIT_AS', hard_bytes=ceiling)
    if _job is not None:
        raise RuntimeError('memory budget already installed in this worker')
    import ctypes as c
    from ctypes import wintypes as w

    class Basic(c.Structure):
        _fields_ = [('process_time', c.c_int64), ('job_time', c.c_int64),
                    ('flags', w.DWORD), ('working_min', c.c_size_t),
                    ('working_max', c.c_size_t), ('active', w.DWORD),
                    ('affinity', c.c_size_t), ('priority', w.DWORD), ('scheduling', w.DWORD)]

    class IO(c.Structure):
        _fields_ = [(key, c.c_uint64) for key in ('read_ops', 'write_ops', 'other_ops',
                                                'read_bytes', 'write_bytes', 'other_bytes')]

    class Extended(c.Structure):
        _fields_ = [('basic', Basic), ('io', IO), ('process_memory', c.c_size_t),
                    ('job_memory', c.c_size_t), ('peak_process', c.c_size_t),
                    ('peak_job', c.c_size_t)]

    kernel = c.WinDLL('kernel32', use_last_error=True)
    kernel.CreateJobObjectW.argtypes = [c.c_void_p, w.LPCWSTR]
    kernel.CreateJobObjectW.restype = w.HANDLE
    kernel.SetInformationJobObject.argtypes = [w.HANDLE, c.c_int, c.c_void_p, w.DWORD]
    kernel.SetInformationJobObject.restype = w.BOOL
    kernel.AssignProcessToJobObject.argtypes = [w.HANDLE, w.HANDLE]
    kernel.AssignProcessToJobObject.restype = w.BOOL
    kernel.GetCurrentProcess.restype = w.HANDLE
    kernel.CloseHandle.argtypes = [w.HANDLE]
    handle = kernel.CreateJobObjectW(None, None)
    if not handle:
        raise c.WinError(c.get_last_error())
    info = Extended()
    info.basic.flags = 0x100 | 0x200  # PROCESS_MEMORY | JOB_MEMORY
    info.process_memory = info.job_memory = ceiling
    if not kernel.SetInformationJobObject(handle, 9, c.byref(info), c.sizeof(info)):
        error = c.get_last_error()
        kernel.CloseHandle(handle)
        raise c.WinError(error)
    if not kernel.AssignProcessToJobObject(handle, kernel.GetCurrentProcess()):
        error = c.get_last_error()
        kernel.CloseHandle(handle)
        raise c.WinError(error)
    _job, _kernel, _info_type = handle, kernel, Extended
    return dict(kind='Windows Job Object commit limit', hard_bytes=ceiling)


def peak_memory():
    if _job is None:
        return None
    import ctypes as c
    from ctypes import wintypes as w
    _kernel.QueryInformationJobObject.argtypes = [w.HANDLE, c.c_int, c.c_void_p, w.DWORD, c.c_void_p]
    _kernel.QueryInformationJobObject.restype = w.BOOL
    info = _info_type()
    if not _kernel.QueryInformationJobObject(_job, 9, c.byref(info), c.sizeof(info), None):
        raise c.WinError(c.get_last_error())
    return info.peak_job
