import subprocess
for a in ["thm9","lem2 2 2","lem2 2 3","lem2 3 2","lem4 1 2","lem4 1 3","lem4 1 4","lem4 2 2","lem4r 2 3 20000000 1","lem4r 3 2 20000000 2","lem4r 3 3 5000000 3","lem4r 2 4 5000000 4","lem4r 4 3 3000000 5","rnd 13 3000 1","rnd 17 100 2"]:
    try: print(subprocess.run(["/root/lab/tmp/proof_check"]+a.split(),capture_output=True,text=True,timeout=200).stdout,end="",flush=True)
    except subprocess.TimeoutExpired: print("timeout",a,flush=True)
