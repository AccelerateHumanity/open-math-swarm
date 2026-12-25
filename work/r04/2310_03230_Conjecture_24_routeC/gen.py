import subprocess
tab=subprocess.run(["python3","table.py"],capture_output=True,text=True).stdout
tab=tab[tab.index("  !["):tab.rindex("{0:")].rstrip()
s=open("template.lean").read().replace("@@TAB@@",tab)
open("solution.lean","w").write(s)
