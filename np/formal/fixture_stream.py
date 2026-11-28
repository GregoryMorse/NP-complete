"""Bounded, serial Lean JSON-line replay with explicit timeout diagnostics."""
import json
import subprocess
import threading


def rows(commands,*,env,cwd,timeout=300):
    for label,command in commands:
        print('Starting fixture batch:',label,flush=True)
        process=subprocess.Popen(command,env=env,cwd=cwd,text=True,encoding='utf-8',
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        expired=threading.Event()
        def stop(proc=process,flag=expired):
            flag.set()
            if proc.poll() is None:proc.kill()
        timer=threading.Timer(timeout,stop);timer.start();errors=[];count=0;last=None
        try:
            for line in process.stdout:
                if not line.strip():continue
                if not line.lstrip().startswith('{'):
                    if len(errors)<20:errors.append(line[:1000])
                    continue
                try:row=json.loads(line)
                except json.JSONDecodeError as error:
                    if expired.is_set():raise TimeoutError(f'Batch {label} timed out after {count} records; last={last}') from error
                    raise ValueError(f'Invalid JSON in batch {label} after {last}: {error}') from error
                count+=1;last=(row.get('case',{}).get('id'),row.get('route','invalid'))
                yield row
                if count%100==0:print('Fixture batch progress:',label,count,last,flush=True)
            status=process.wait()
            if expired.is_set():raise TimeoutError(f'Batch {label} timed out after {count} records; last={last}')
            if status or errors:raise RuntimeError(f'Batch {label} exit={status}: '+''.join(errors))
            print('Completed fixture batch:',label,count,'records',flush=True)
        finally:
            timer.cancel()
            timer.join()
            if process.poll() is None:process.kill();process.wait()
            process.stdout.close()
