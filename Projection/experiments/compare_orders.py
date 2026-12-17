"""Direct three-slot capped recurrence versus the binary formula. Python 3.10+."""
from itertools import accumulate

def capped(K):
    table = [0]
    prefix = [0]
    for s in range(1,K+1):
        # Retained sizes j <= s-1-j. Omitted size ranges from 0 to min(j,K-s).
        best = max(table[j]+table[s-1-j]+prefix[min(j,K-s)] for j in range((s-1)//2+1))
        table.append(1+best)
        prefix.append(max(prefix[-1],table[-1]))
    return 1+max(table[:K])

def binary(K,D):
    S = K+2
    P = 1 << ((2*S//3).bit_length()-1)
    assert 3*P <= 2*S < 6*P
    numerator = D[P]+D[S-P]-2
    assert numerator % 2 == 0
    return numerator//2

if __name__ == '__main__':
    limit = 512
    D = list(accumulate((1 << j.bit_count() for j in range(limit+2)), initial=0))
    print("K,capped,digital")
    for k in range(1,limit+1):
        a,b = capped(k),binary(k,D)
        assert a==b,(k,a,b)
        print(k,a,b,sep=',')
