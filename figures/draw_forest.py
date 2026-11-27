"""A four-vertex tight example for the forest relaxation step."""
from pathlib import Path
from itertools import combinations
from math import sqrt

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

out=Path(__file__).resolve().parents[1] / "paper" / "figures"
out.mkdir(exist_ok=True)
pos={"b":(0,0),"a":(0,1),"c":(-sqrt(3)/2,-.5),"d":(sqrt(3)/2,-.5)}
fig, panels=plt.subplots(1,2,figsize=(5.55,2.48),layout="constrained")
for ax, spoke, rim, title in zip(panels,[.5,0],[.25,.5],
                                  [r"$x$: a unit packing", r"$z$: a relaxed point"]):
    for v,w in combinations(pos,2):
        is_spoke="b" in (v,w)
        value=spoke if is_spoke else rim
        a,c=pos[v]; b,d=pos[w]
        ax.plot([a,b],[c,d],lw=1.35 if value else 1.1,
                color="#884027" if is_spoke else "#2d4f65",
                ls="-" if value else (0,(3,3)),zorder=1)
        if (is_spoke and w=="a") or {v,w}=={"c","d"}:
            label={0:"0",.25:r"$1/4$",.5:r"$1/2$"}[value]
            ax.text((a+b)/2+.16 if is_spoke else (a+b)/2,
                    (c+d)/2 if is_spoke else (c+d)/2-.18,
                    label,ha="center",va="center",fontsize=10)
    for name,(x,y) in pos.items():
        ax.text(x,y,name,va="center",ha="center",fontsize=10,
                bbox=dict(boxstyle="circle,pad=.17",fc="white",ec="#343434",lw=.85))
    ax.set_aspect("equal")
    ax.set(xlim=(-1.1,1.1),ylim=(-.84,1.2),title=title)
    ax.axis("off")
fig.savefig(out/"forest.pdf",facecolor="white")
plt.close(fig)
