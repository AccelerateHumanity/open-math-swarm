# asymptotic sign coherence on the quiver of the sphere with 3 boundary components, one marked point each (rank 6)
# exchange graph seeds keyed by set of g-vector-like data: use unordered set of columns of G via C,G,B mutation
import sys, itertools
import numpy as np
from collections import deque
# triangulation: front/back? arcs: a12,a12',a23,a23',a13,a13' : build from two-triangle gluing.
# Start: hexagon model. central triangles (12,23,13) and (12',23',13'), boundary triangles: need (x,x',bdry_i)
# arcs 12 and 12' : m1-m2 ; to have boundary i in a triangle its two sides both have endpoint m_i & common other end.
# triangles: (12,12',b1)? sides 12,12' + boundary at 1 : ok; (23,23',b2); (13,13',b3): each arc in exactly 2 triangles.
