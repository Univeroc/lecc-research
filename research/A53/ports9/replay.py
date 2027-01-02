from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import re
top=Path(__file__).resolve().parent
src=top/'P0_PORTS_NINE_RESULT.md'
if not src.exists():src=top.parent/src.name
report=src.read_text(encoding='utf8')
with TemporaryDirectory(prefix='ports9_') as work:
 p=Path(work)
 pieces=re.findall(r'^#### A53/ports9/(\S+)\n\n~~~\w+\n(.*?)^~~~$',report,re.M|re.S)
 assert len(pieces)==11
 (p/src.name).write_text(report,encoding='utf8')
 for name,data in pieces:
  assert (top/name).read_text(encoding='utf-8-sig').strip()==data.strip(), name
  (p/name).write_text(data,encoding='utf8')
  print('match',name,flush=True)
 def verify(cmd,name):
  s=run(cmd,cwd=p,capture_output=True,text=True,check=True).stdout
  print(s,flush=True)
  norm=lambda s:re.sub(r' sec=\S+','',s.strip())
  assert norm(s)==norm((p/name).read_text()),name
  print('PASSED',name,flush=True)
 import sys
 for f in ['cert18','structure','small']:verify([sys.executable,f+'.py'],f+'.log')
 for exe,src,flags,limit in [('all_signs','all_signs',[],10),('minimal','range',['-DMINIMAL'],11),('direct','all_signs',['-DDIRECT'],9)]:
  run(['clang++','-Wall','-O3','-march=native','-std=c++17',*flags,src+'.cpp','-o',exe+'.exe'],cwd=p,check=True)
  verify([str(p/(exe+'.exe')),str(limit)],exe+'.log')
 print('All embedded sources and output checked.')
