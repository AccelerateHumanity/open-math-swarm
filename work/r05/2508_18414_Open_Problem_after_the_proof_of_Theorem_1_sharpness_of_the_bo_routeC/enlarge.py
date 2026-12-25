# all canonical classes allowed by the exact 5-point tables (no 6-point LP used)
import numpy as np
L=np.fromfile('/root/lab/tmp/leaves6c.bin',dtype=np.uint64).reshape(-1,3); H=np.unique(L[:,2]); H.tofile('/root/lab/tmp/H6x.bin'); print(len(H))
