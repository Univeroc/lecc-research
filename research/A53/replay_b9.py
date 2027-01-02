"""P0 nine-deficit proof bundle. Run python replay_b9.py [--full].
The full option rebuilds each search in a temporary directory and compares its output.
Requires Python 3.11+ (assertions on), Z3 and clang++ or g++ with C++20.
"""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import hashlib

D=Path(__file__).resolve().parent
def lines(name):
    return (D/name).read_text(encoding='utf-8-sig').splitlines()

def step(args,seconds=240):
    proc=subprocess.run(args, cwd=D,check=True,capture_output=True,timeout=seconds)
    return proc.stdout.decode('utf8').splitlines()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    if not __debug__: raise RuntimeError("Run without -O")
    print('Checking the row data, the independent three-external-colour encoding, and saved search records.',flush=True)
    assert step([sys.executable,'p0_b9_palette.py'])==lines('P0_B9_PATTERNS.txt')
    assert step([sys.executable,'p0_b9_palette_z3.py'])==['allocations 108','unsat']
    compiler=shutil.which("clang++") or shutil.which("g++")
    if not compiler:raise RuntimeError("C++20 compiler required on PATH")
    print(*step([sys.executable,'p0_b9_audit.py']),sep='\n')
    root_rows=[s for s in lines("p0_b9_pairall.out") if s.startswith("CASE ")]
    assert root_rows==[s for s in lines("p0_b9_fourfull.out") if s.startswith("CASE ")]
    assert len(set(root_rows))==len(root_rows)==504
    assert all(s.split()[3:].count('512')==2 for s in root_rows)
    print(*step([sys.executable,'p0_b9_ports_crosscheck.py']),sep='\n')
    data=step([sys.executable,'p0_b9_match_verify.py'])
    assert data==lines('p0_b9_match_verify.log')
    print(*data,sep='\n')
    assert len([s for s in lines('p0_b9_marked.out') if s.startswith('T ')])==2440
    if args.full:
        with tempfile.TemporaryDirectory() as temp:
            for src,dst in [('p0_b9_all','p0_b9_all3'),('p0_b9_pairall','p0_b9_pairall'),
                            ('p0_b9_marked','p0_b9_marked')]:
                exe=Path(temp)/(src+'.exe')
                print('Rebuilding',src,flush=True)
                cmd=[compiler,'-std=c++20','-O3',str(D/(src+'.cpp')),'-o',str(exe)]
                if sys.platform=="win32":cmd.append("-static")
                subprocess.run(cmd,check=True,timeout=180)
                p=subprocess.run([str(exe)],input=(D/'P0_B9_PATTERNS.txt').read_bytes(),capture_output=True,check=True,timeout=1800)
                for suffix,output in [('out',p.stdout),('log',p.stderr)]:
                    assert output.decode('utf8').splitlines()==lines(dst+'.'+suffix),src+' '+suffix
                print(src,'output and counters exactly matched',flush=True)
    print('PASS', 'full rebuild' if args.full else 'local checks and saved outputs only')
if __name__=='__main__':main()
