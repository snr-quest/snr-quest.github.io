"""Rebuild the critical example figure with NumPy, Matplotlib and a CJK font."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from crosscheck import steering

plt.rcParams.update({"font.family":["Microsoft YaHei","DejaVu Sans"],
                     "axes.unicode_minus":False,"font.size":12})
n=32
d=np.pi/n
g=1/(2*np.cos(d))
p=(1-g+np.sqrt((1-g)**2+8))/4
phi=np.arccos(p)
t=np.linspace(-1.5,1.5,6001)
V=steering(n,[-1.5,-.5,.5,1.5])
u=V.conj().T@steering(n,t)
def retained(angle):
    z=np.exp(1j*np.array([0,angle,-angle,0]))*np.array([1,-1,1,-1])/2
    return 100*((abs(u)**2).sum(axis=0)-abs(z.conj()@u)**2)
a=retained(phi)
b=retained(0)
fig,ax=plt.subplots(figsize=(10,4.9),dpi=155)
fig.subplots_adjust(left=.09,right=.97,bottom=.18,top=.75)
fig.text(.05,.91,'四个关键方向保留率相同，方向之间却有差距',fontsize=19,color='#143733')
fig.text(.05,.83,'32 阵元  /  3 路接收  /  扇区半宽 1.5 个 DFT 栅格',color='#46635f',fontsize=12)
ax.plot(t,a,color='#00695d',lw=2.8,label='相位构造')
ax.plot(t,b,color='#bd4f23',lw=2,ls=(0,(4,2)),label='相邻相加')
ax.axhline(75,color='#4b5d59',ls=':',lw=1)
ax.scatter([-1.5,-.5,.5,1.5],[75]*4,s=52,color='#00695d',edgecolors='white',zorder=5)
ix=np.argmin(b[:3000])
print('sample',t[ix],b[ix],min(a))
ax.annotate(f'采样最低 {b[ix]:.2f}%',(t[ix],b[ix]),xytext=(-1.4,66),arrowprops={'arrowstyle':'->','color':'#bd4f23'},color='#973d1b')
ax.set_xlim(-1.55,1.55)
ax.set_ylim(63,101)
ax.set_xticks(np.arange(-1.5,1.6,.5))
ax.set_yticks([65,75,85,95],labels=['65%','75%','85%','95%'])
ax.grid(axis='x',color='#dee8e4')
ax.spines[['top','right','left']].set_visible(False)
ax.spines['bottom'].set_color('#d5dfdc')
ax.tick_params(length=0,pad=6,colors='#405b58')
ax.set_xlabel('空间频率偏差 t（DFT 栅格）',labelpad=8,color='#405b58')
fig.legend(*ax.get_legend_handles_labels(),ncol=2,frameon=False,loc='upper right',bbox_to_anchor=(.98,.9))
fig.savefig(Path(__file__).with_name('critical.png'))
