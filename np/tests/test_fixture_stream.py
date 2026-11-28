"""The typed replay transport must fail closed and reap its own children."""
from contextlib import closing
import ctypes
import os
from pathlib import Path
import sys
import unittest

from np.formal.fixture_stream import rows


ROOT=Path(__file__).resolve().parents[2]


def command(code):
    return [sys.executable,'-u','-c',code]


class FixtureStreamTests(unittest.TestCase):
    def collect(self,code,timeout=5):
        return list(rows([('test',command(code))],env=dict(os.environ),cwd=ROOT,timeout=timeout))

    def test_ordered_complete_batches(self):
        result=list(rows([('first',command('print(\'{"u":0}\')')),
            ('second',command('print(\'{"u":1}\')'))],env=dict(os.environ),cwd=ROOT,timeout=5))
        self.assertEqual(result,[{'u':0},{'u':1}])

    def test_malformed_json_rejected(self):
        with self.assertRaises(ValueError):self.collect('print("{broken")')

    def test_reported_lean_error_rejected(self):
        with self.assertRaises(RuntimeError):self.collect('print("error: rejected proof")')

    def test_nonzero_after_valid_row_rejected(self):
        with self.assertRaises(RuntimeError):self.collect('print(\'{"u":0}\');raise SystemExit(3)')

    def test_timeout_without_row(self):
        with self.assertRaises(TimeoutError):self.collect('import time;time.sleep(30)',timeout=0.2)

    def test_timeout_mid_row(self):
        with self.assertRaises(TimeoutError):
            self.collect('import sys,time;sys.stdout.write(\'{"u":\');sys.stdout.flush();time.sleep(30)',timeout=0.2)

    def test_consumer_close_terminates_child(self):
        with closing(rows([('consumer-close',command(
            'import json,os,time;print(json.dumps({"pid":os.getpid()}));time.sleep(30)'))],
            env=dict(os.environ),cwd=ROOT,timeout=5)) as records:
            pid=next(records)['pid']
            if os.name=='nt':
                from ctypes import wintypes
                kernel=ctypes.WinDLL('kernel32',use_last_error=True)
                kernel.OpenProcess.argtypes=[wintypes.DWORD,wintypes.BOOL,wintypes.DWORD]
                kernel.OpenProcess.restype=wintypes.HANDLE
                kernel.WaitForSingleObject.argtypes=[wintypes.HANDLE,wintypes.DWORD]
                kernel.WaitForSingleObject.restype=wintypes.DWORD
                kernel.CloseHandle.argtypes=[wintypes.HANDLE]
                kernel.CloseHandle.restype=wintypes.BOOL
                handle=kernel.OpenProcess(0x100000,False,pid)
                self.assertTrue(handle)
        if os.name=='nt':
            try:self.assertEqual(kernel.WaitForSingleObject(handle,1000),0)
            finally:self.assertTrue(kernel.CloseHandle(handle))
        else:
            with self.assertRaises(ProcessLookupError):os.kill(pid,0)


if __name__=='__main__':unittest.main()
