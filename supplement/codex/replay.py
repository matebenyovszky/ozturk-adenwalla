from pathlib import Path
import subprocess,sys,ast
base=Path(__file__).resolve().parent
def run(stem):
    p=subprocess.run([sys.executable,'-B','-W','error',stem+'.py'],cwd=base,check=True,capture_output=True,text=True)
    s=p.stdout.splitlines()
    if s[-1]!='PASS':raise RuntimeError(stem)
    print(stem,'PASS',flush=True)
    return s
if __name__=='__main__':
    data={s:run(s) for s in ('ozturk_102','ozturk_104','split_family','spectrum','audit_spectrum','binary','audit_binary')}
    first={int(s.split()[1]):ast.literal_eval(s.split('pairs ')[1]) for s in data['binary'] if s.startswith('k ')}
    second={int(s.split()[0]):ast.literal_eval(s[s.index('['):]) for s in data['audit_binary'] if '[' in s}
    if first!=second or set(first)!=set(range(5,11)):raise RuntimeError((first,second))
    print('All binary spectra through ten agree.')

