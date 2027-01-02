"""Replay local proof checks in a private copy. No search or optional dependency by default."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, sys, shutil, json

base=Path(__file__).resolve().parent

def run():
    with TemporaryDirectory(prefix='p0_ports_') as tmp:
        for pattern in ['ports_*.py','ports_*.json','portorbit_*.py']:
            for file in base.glob(pattern):shutil.copy2(file,Path(tmp)/file.name)
        def execute(name,*args):
            print('>>>',name,*args,flush=True)
            subprocess.run([sys.executable,'-X','utf8',name,*args],check=True,cwd=tmp)
        if '--generate' in sys.argv:
            execute('ports_min.py')
            assert json.loads((base/'ports_min.json').read_text())==json.loads((Path(tmp)/'ports_min.json').read_text())
            execute('ports_count.py')
            assert set(json.loads((base/'ports_cert.json').read_text()))==set(json.loads((Path(tmp)/'ports_cert.json').read_text()))
        execute('ports_audit.py')
        execute('ports_disk.py')
        assert json.loads((base/'ports_disk_vectors.json').read_text())==json.loads((Path(tmp)/'ports_disk_vectors.json').read_text())
        if '--examples' in sys.argv:
            for opt in ((),('--large',),('--bare',)):execute('ports_fixed.py',*opt)
            execute('portorbit_realize.py')
            execute('portorbit_example.py')
    print('PASS',sys.version.split()[0],sys.argv[1:])
if __name__=='__main__':
    assert __debug__
    run()
