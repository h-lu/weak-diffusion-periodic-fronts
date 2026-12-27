// Independent dyadic enclosure of the displaced cubic inequalities.
// All endpoints in the proof are integers times powers of two. Native
// floating point is used to suggest cuts and integer square roots.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using std::array;
using std::vector;
using std::min;
using std::max;
using std::int64_t;
using std::uint64_t;
__extension__ using Big = __int128;
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
inline void need(bool value, const char *why) {
    if (!value) throw std::logic_error(why);
}

// Every nonzero integer significand has 53 bits. A signed shift
// to the right rounds toward minus infinity in C++20.
struct F {
    static constexpr int64_t unit=int64_t(1)<<52;
    int64_t m;
    int e;
    F(int64_t v,int power) : m(v),e(power) {}
    F(double x=0) {
        uint64_t bits=std::bit_cast<uint64_t>(x);
        e=int((bits>>52)&2047)-1075;
        if (x==0) { m=0;e=0; return; }
        need(e>-1075 && e<972,"input constant");
        m=unit+int64_t(bits&(unit-1));
        if (bits>>63) m=-m;
    }
    double value() const { return std::ldexp(double(m),e); }
    int integer_down(int k=0) const {
        if (m==0) return 0;
        need(m>=0 && e+k<=0,"integer floor");
        return int(m>>min(62,-e-k));
    }
    int integer_up(int k=0) const {
        int q=integer_down(k);
        return q+((m!=0) && (-e-k>60 || (int64_t(q)<<(-e-k))<m));
    }
};
inline F operator-(F a) { return {-a.m,a.e}; }
inline bool operator<(F a,F b) {
    if (a.e==b.e) return a.m<b.m;
    if (a.m<=0 || b.m<=0) {
        if (a.m>=0 || b.m>=0) return a.m<b.m;
        return a.e>b.e;
    }
    return a.e<b.e;
}
inline bool operator>(F a,F b) { return b<a; }
inline bool operator<=(F a,F b) { return !(b<a); }
inline bool operator>=(F a,F b) { return !(a<b); }
inline F times2(F a,int k) {
    if (a.m) a.e+=k;
    return a;
}
inline F nonneg(F a) { return a.m<0?F(0):a; }
inline F normalize(int64_t m,int e) {
    if (!m) return F(0);
    uint64_t mag=uint64_t(m<0?-m:m);
    int k=std::countl_zero(mag)-11;
    if (k<0) {
        need(k==-1,"normalization");
        int64_t u=-((-m)>>1);
        need((u>=F::unit && u<2*F::unit) || (u<=-F::unit && u>-2*F::unit),"carry");
        return {u,e+1};
    }
    return {m*(int64_t(1)<<k),e-k};
}
inline F sum(F a,F b) {
    if (!a.m) return b;
    if (!b.m) return a;
    if (a.e<b.e) std::swap(a,b);
    int k=min(62,a.e-b.e);
    return normalize(a.m-((-b.m)>>k),a.e);
}
inline F plus_down(F a,F b) { return -sum(-a,-b); }
inline F times(F a,F b) {
    Big m=Big(a.m)*b.m;
    return normalize(-int64_t((-m)>>52),a.e+b.e+52);
}
inline F times_down(F a,F b) { return -times(-a,b); }
inline F by(F a,F b) {
    need(b.m>0,"positive divisor");
    Big m=Big(a.m)*(2*F::unit);
    if (m>0) m+=b.m-1;
    return normalize(int64_t(m/b.m),a.e-b.e-53);
}
inline F by_down(F a,F b) { return -by(-a,b); }
inline F sqr(F a) { return times(a,a); }
inline F irt(F a,bool upper=true) {
    need(a.m>=0,"integer root");
    if (!a.m) return a;
    int k=52+(a.e&1);
    Big v=Big(a.m)<<k;
    // No accuracy of the initial guess is used.
    int64_t n=int64_t(std::sqrt(double(v)));
    need(n>0 && n<=4*F::unit,"root guess");
    while (Big(n)*n>v) --n;
    while (Big(n+1)*(n+1)<=v) ++n;
    if (upper && Big(n)*n<v) ++n;
    return normalize(n,(a.e-k)/2);
}
struct Box {
    F a,b;
    Box(F x=0):a(x),b(x){}
    Box(double x):a(x),b(x){}
    Box(F x,F y):a(x),b(y) { need(x<=y,"inverted enclosure"); }
    Box pos() const { return {nonneg(a),nonneg(b)}; }
};
inline Box operator+(Box x,Box y) { return {plus_down(x.a,y.a),sum(x.b,y.b)}; }
inline Box operator-(Box x,Box y) { return {plus_down(x.a,-y.b),sum(x.b,-y.a)}; }
inline Box operator-(Box x) { return {-x.b,-x.a}; }
inline Box operator*(Box x,Box y) {
    if (x.a.m>=0) {
        return {times_down(y.a.m<0?x.b:x.a,y.a),times(y.b.m<0?x.a:x.b,y.b)};
    }
    if (x.b.m<=0) {
        return {times_down(y.b.m>=0?x.a:x.b,y.b),times(y.a.m>=0?x.b:x.a,y.a)};
    }
    if (y.a.m>=0) return {times_down(x.a,y.b),times(x.b,y.b)};
    if (y.b.m<=0) return {times_down(x.b,y.a),times(x.a,y.a)};
    return {min(times_down(x.a,y.b),times_down(x.b,y.a)),
            max(times(x.a,y.a),times(x.b,y.b))};
}
inline Box operator/(Box x,Box y) {
    need(y.a.m>0,"positive interval divisor");
    return {by_down(x.a,x.a.m<0?y.a:y.b),by(x.b,x.b.m<0?y.b:y.a)};
}
inline Box ratio(int a,int b) { return Box(a)/b; }
inline Box sqrB(Box x) { return (x*x).pos(); }
inline Box rt(Box x) { return {irt(nonneg(x.a),false),irt(x.b)}; }
inline Box lesser(Box x,Box y) { return {min(x.a,y.a),min(x.b,y.b)}; }
inline Box greater(Box x,Box y) { return {max(x.a,y.a),max(x.b,y.b)}; }
inline Box both(Box x,Box y) { return {min(x.a,y.a),max(x.b,y.b)}; }

// Product approximation by binomial powers with integer exponent.
// For |x|/n <= 1/2, (1+x/n)^n <= exp x <= (1-x/n)^(-n).
Box exponential(Box x) {
    constexpr int k=34;
    Box u{times2(x.a,-k),times2(x.b,-k)};
    need(u.a>-.5 && u.b<.5,"exponential range");
    F low=plus_down(1,u.a),high=by(1,plus_down(1,-u.b));
    for (int i=0;i<k;++i) {
        low=times_down(low,low); high=sqr(high);
    }
    return {low,high};
}
// log(1/(1-u)) = sum u^j/j. Normalize to 1 <= x <= 2 first.
Box log12(Box x) {
    Box u=1-1/x;
    need(u.a>=0 && u.b<=.5,"logarithm normalization");
    Box p(0,0x1p-4);
    for (int i=42;i>=1;--i) p=ratio(1,i)+p*u;
    return p*u;
}
Box logarithm(F x) {
    need(x.m>0,"positive log");
    static const Box ln2=log12(2);
    return (x.e+52)*ln2+log12(times2(x,-x.e-52));
}
Box logB(Box x) { return both(logarithm(x.a),logarithm(x.b)); }
Box mass(Box r) {
    // -2 log(1-r/2) with remainder bound uniform down to zero
    if (r.b>=.5) return -2*logB(1-r*.5);
    Box t=r*.5, v(0,.125);
    for (int i=20;i>0;--i) v=ratio(1,i)+v*t;
    return v*r;
}
Box atan(Box z) { return .5*logB((1+z)/(1-z)); }
Box xTail(Box r) { return .5*logB(2/r-1); }
Box cshift(Box r) {
    return (ratio(29,40)*rt(10)-.5-r)*.25;
}
Box rad(Box delta,Box a) {
    return 2/(1+rt(1+4*a/delta));
}
Box top(Box a,Box t=1) {
    return a+.5*t+rt(t*(a+.25*t));
}
Box floor_shift(Box a,Box z,Box t=1) {
    Box h=.5*(t-a*(1-z*z)/z);
    return h+rt(h*h+t*a/z);
}
const Box m0=ratio(525,1000), m1=ratio(526,1000), Vminus=ratio(105,1000);
const Box ah=ratio(45,100);
const Box dmean=ratio(525,1000), acl=ratio(957,1000);


// Exact rational inequalities decide each root of the cubic.
static constexpr int bits=38;
static constexpr int64_t A=int64_t(1)<<bits;
Box q(int64_t t) {
    if (t==0) return 1;
    if (t==A) return 2;
    int64_t lo=0,hi=A;
    while (lo+1<hi) {
        int64_t z=(lo+hi)/2;
        if (Big(z)*z*(3*A+z)<=4*Big(t)*A*A) lo=z;
        else hi=z;
    }
    return 1+Box(double(lo)/A,double(hi)/A);
}
Box speed(int64_t t) {
    Box d=ratio(3,50)*rt(10);
    return rt(10)*(1/(q(t)+d)+1/(q(A-t)-d))/7;
}
Box speedSign(int64_t t) {
    Box d=ratio(3,50)*rt(10);
    Box u=q(t),v=q(A-t);
    return (u*u-1)*sqrB(u+d)-(v*v-1)*sqrB(v-d);
}
struct Slice {
    Box t,dm;
    bool tail;
};
vector<Slice> slices(int n) {
    int64_t a=A/4,b=A/2;
    while (b-a>16) {
        int64_t m=(a+b)/2;
        Box z=speedSign(m);
        if (z.a>0) b=m;
        else if (z.b<0) a=m;
        else break;
    }
    need(b-a<256 && speedSign(a).b<0 && speedSign(b).a>0,"minimum location");
    Box d=ratio(3,50)*rt(10);
    Box base=rt(10)/7*(1/(both(q(a),q(b))+d)+1/(both(q(A-b),q(A-a))-d));
    need(base.a>m0.b && base.b<m1.a,"speed minimum");
    vector<Slice> result;
    for (bool tail:{true,false}) {
        int64_t left=tail?A:0;
        Box w=speed(left);
        for (int i=1;i<=n;++i) {
            // Cubic partitions in t at the low end, quadratic at the high end.
            int64_t right=tail?A-((A-b)*i*i)/(n*n):(a*i*i*i)/(n*n*n);
            need(tail?right<left:right>left,"variation partition");
            Box t=both(double(left)/A,double(right)/A);
            Box v=speed(right);
            Box dm=(w-v).pos();
            if (i==n) {
                dm.b=(w-base).b;
                t=both(t,Box(double(a)/A,double(b)/A));
            }
            result.push_back({t,dm,tail});
            left=right; w=v;
        }
    }
    return result;
}

// For 0<=u<=1 the alternating series bounds are one term apart.
Box decay(Box u) {
    need(u.a>=0 && u.b<=1,"decay argument");
    Box h(0,1);
    for (int j=12;j>=1;--j) h=1-u*h/j;
    return h;
}
struct Segment { int l,r; };
struct Column {
    F norm,DD,right,dy,speed;
};
struct Kernel {
    int n;
    static constexpr int depth=10;
    static constexpr double h=1./(1<<depth);
    vector<Box> p,q,Y;
    vector<Column> C;
    F gmax;
    explicit Kernel(double X) : n(int(X/h)),p(n+1),q(n+1),Y(n+1) {
        need(n*h==X && n>0,"kernel end");
        Box d=decay(2*h),t(1);
        vector<Box> b(n+1);
        for (int i=0;i<=n;++i) {
            Y[i]=2*t/(1+t);
            b[i]=Y[i]*(2-Y[i]);
            t=t*d;
        }
        // Positive initial value and outward derivative. Compare the
        // integral equation with its initial tangent and terminal chord.
        auto advance=[&](Box z,Box& v,int i) {
            Box k=both(b[i],b[i+1]);
            Box base=z+h*v;
            Box low=base+.5*h*h*k*z;
            Box high=base/(1-.5*h*h*k);
            Box u(low.a,high.b);
            v=v+h*k*(z+Box((.5*h*v).a,(.5*(u-z)).b));
            return u;
        };
        Box v=0;
        p[0]=1;
        for (int i=1;i<=n;++i) p[i]=advance(p[i-1],v,i-1);
        v=1/p[n]; q[n]=0;
        for (int i=n-1;i>=0;--i) q[i]=advance(q[i+1],v,i);
        // Precompute distances once per kernel.
        int width=max(1,n/384);
        vector<F> upper;
        for (int j=0;j<n;j+=width) upper.push_back(diagonal({j,min(j+width,n)}));
        int stride=max(1,n/168);
        for (int i=0;i<n;i+=stride) {
            Segment z{i,min(n,i+stride)};
            F top=diagonal(z),far;
            gmax=max(gmax,top);
            for (int j=0;j<n;j+=width) {
                Segment w{j,min(n,j+width)};
                F d=max(z.r-w.l,w.r-z.l)*h;
                F s=sum(sum(top,upper[j/width]),-times2(small(z,w),1));
                far=max(far,min(s,d));
            }
            C.push_back({top,irt(far),q[i].b,(Y[i]-Y[z.r]).b,b[z.r].a});
        }
    }
    F diagonal(Segment s) const {
        // Product of the largest r and b on each small interval.
        F ret;
        for (int i=s.l;i<s.r;++i) ret=max(ret,times(p[i+1].b,q[i].b));
        if (s.l==s.r) ret=times(p[s.l].b,q[s.l].b);
        return ret;
    }
    F small(Segment a,Segment b) const {
        return times_down(p[min(a.l,b.l)].a,q[max(a.r,b.r)].a);
    }
    Segment range(F low,F high) const {
        int a=nonneg(low).integer_down(depth),b=nonneg(high).integer_up(depth);
        need(a<=n && a<=b,"kernel location");
        return {a,min(n,b)};
    }
};

struct Band {
    Box d,a,z;
    F cap;
    Band(Box delta,Box r) {
        a=cshift(delta); z=1-r;
        d=Box(max(F(1),floor_shift(a.a,z.a).a),top(a.b).b);
        cap=(ratio(4,3)*(1+delta+2*a)).b;
        need(z.a>0 && a.a>0 && d.b<1.8,"geometry");
    }
};
struct Site {
    F g,m,m2,rmin,rmax,inner;
};
struct Index {
    bool plus;
    Box dm,x;
    Site site;
};
struct Locations {
    Site end;
    vector<Index> nodes;
    F average,drift;
    Locations(const vector<Slice>& t,const Band& d,const Kernel* K) {
        Segment head{0,0};
        auto site=[&](Box l,Box x,F weight,bool first) -> Site {
            if (!K) {
                F g=ratio(1387,1000).b;
                if (l.a.m==0) {
                    F m=(ratio(37,100)*rt(l.b)*(ratio(24,10)+.5*logB(2/l.b))).b;
                    return {0,irt(times(m,weight)),m,0,0,0};
                }
                Box k=2*ah/l.a;
                Box s=.5*logB(k+rt(1+sqrB(k)));
                F m=(s+2*logB(1+exponential(-2*s))).b;
                g=max(g,m);
                return {g,times(irt(g),weight),times(g,weight),0,0,0};
            }
            Box h=d.a.a/(d.a.a/d.z.a+x.b*d.d.b);
            F b=K->n*Kernel::h;
            if (l.a.m>0) {
                Box k=2*d.a.b/l.a;
                b=min(b,(.5*logB(k+rt(1+k*k))).b);
                Box large=greater(1,d.d.b*x.b/l.a);
                b=min(b,logB(rt(large)+rt((large-1).pos())).b);
            }
            auto s=K->range(atan(h).a,b);
            if (first) head=s;
            F g=K->diagonal(s);
            return {g,times(irt(g),weight),times(g,weight),K->p[s.l].a,K->p[s.r].b,K->small(head,s)};
        };
        end=site(1,1,1,true);
        for (const auto& s:t) {
            F a=max(s.t.a,(floor_shift(d.a.a,d.z.a,s.t.a)/d.d.b).a);
            F b=min((1-(1-s.t.b)/d.d.b).b,(top(d.a.b,s.t.b)/d.d.a).b);
            if (d.z.b<1) b=min(b,(s.t.b/(d.d.a*(1-d.z.b)*(1+d.z.b))).b);
            Box x(a,min(F(1),b));
            nodes.push_back({s.tail,s.dm,x,site(s.t,x,s.dm.b,false)});
            if (s.tail) {
                F diff=(d.a.b*(1-s.t.a)/s.t.a).b;
                need(diff<.72,"displacement");
                average=sum(average,times(s.dm.b,irt(diff)));
                drift=sum(drift,times(s.dm.b,diff));
            }
        }
    }
};


// Store bounds for a fixed logarithmic pressure. The estimate on g here
// uses just the linear and quadratic bounds on the convex gap.
struct Row {
    Box A,V;
    F edge;
    bool zero;
    explicit Row(F s) :zero(!s.m) {
        if (zero) {
            A=Box(times2(acl.a,-1),m0.b);
            return;
        }
        V=1/(exponential(s)-1);
        Box gap=lesser(s,.125*(s*s));
        Box upper=s+ratio(1,5)*gap;
        A=Box((acl*V*((1+V)*s-1)).a,(V*((1+V)*upper-1)).b);
        edge=upper.b;
        need(A.a>=0 && A.b<.54,"response mean");
    }
    F phiHigh(F x) const {
        return zero?sum(1,-x):by(times(V.b,sum(1,-x)),plus_down(V.b,x));
    }
    F phiLow(F x) const {
        return zero?plus_down(1,-x):by_down(times_down(V.a,plus_down(1,-x)),sum(V.a,x));
    }
};
vector<Row> rows(int perUnit,bool infinite) {
    vector<Row> r;
    int limit=infinite?48:18;
    for (int i=0;i<=perUnit*limit;++i) {
        r.emplace_back(F(double(i)/perUnit));
        need(i==0 || r[i].edge>r[i-1].edge,"pressure partition");
    }
    return r;
}

struct Estimates {
    F J,neg,positive,moment,error,pairing;
    Estimates(const Locations& g,const Row& s,const Row* w) {
        F lower=m0.a,upper=sum(m1.b,Vminus.b),u=s.A.b,v=w?w->A.a:F(0);
        vector<std::pair<F,F>> coeff;
        coeff.reserve(g.nodes.size());
        for (const auto& i:g.nodes) {
            F a=min(F(1),s.phiHigh(i.x.a)),b=w?w->phiLow(i.x.b):F(0);
            if (i.plus) {
                upper=sum(upper,times(a,i.dm.b));
                lower=plus_down(lower,times_down(b,i.dm.a));
                coeff.emplace_back(a,0);
            } else {
                lower=plus_down(lower,times_down(plus_down(1,-a),i.dm.a));
                coeff.emplace_back(nonneg(sum(u,-b)),nonneg(sum(a,-v)));
            }
        }
        F pos=times(u,m1.b),small=by_down(times_down(v,m0.a),upper);
        F shift=by(u,lower);
        F lnorm=times(shift,g.average);
        error=times(shift,g.drift);
        F negative,pr=times(pos,g.end.rmax),nr;
        F H=times(pos,g.end.m2),M=times(pos,g.end.m),N;
        for (size_t j=0;j<coeff.size();++j) {
            const Index& ix=g.nodes[j];
            const Site& p=ix.site;
            F a=coeff[j].first,b=coeff[j].second;
            M=sum(M,times(a,p.m));
            N=sum(N,times(b,p.m));
            H=sum(H,times(sum(a,b),p.m2));
            F m=times(a,ix.dm.b),n=times(b,ix.dm.b);
            pr=sum(pr,times(m,p.rmax)); nr=sum(nr,times(n,p.rmax));
            pos=sum(pos,m); negative=sum(negative,n);
            coeff[j].second=by(n,lower);
        }
        pairing=sum(error,by(H,lower));
        M=by(M,lower); N=by(N,lower);
        positive=by(pos,lower); negative=by(negative,lower);
        moment=by(pr,lower);
        J=sum(lnorm,irt(sum(sqr(M),sqr(N))));
        if (!g.end.rmin.m) return;
        F corr;
        for (size_t j=0;j<coeff.size();++j) {
            const Site& k=g.nodes[j].site;
            F u=times(negative,k.g);
            F v=times2(times_down(small,k.inner),1);
            corr=sum(corr,times(coeff[j].second,nonneg(sum(u,-v))));
        }
        F e=times2(times(error,sum(positive,negative)),1);
        J=min(J,irt(sum(sum(sqr(M),sqr(lnorm)),sum(e,corr))));
        F h=sum(by(by(nr,lower),g.end.rmin),-small);
        neg=times(g.end.g,nonneg(sum(h,times(1.5,error))));
    }
    F rank(Column c) const {
        F m=min(times(J,irt(c.norm)),
                sum(error,min(times(c.norm,positive),times(c.right,moment))));
        return sum(sum(neg,m),times(J,c.DD));
    }
};
void globalTable(const vector<Slice>& s) {
    Band b(Box(0,0x1p-46),Box(0,0x1p-10));
    b.d.a=ratio(133,100).a;
    auto e=rows(48,true);
    Locations sites(s,b,nullptr);
    F norm,angle,an,aa;
    for (int i=int(e.size())-1;i>=0;--i) {
        Estimates z(sites,e[i],i+1<int(e.size())?&e[i+1]:nullptr);
        norm=max(norm,z.J); angle=max(angle,z.pairing);
        // The suffix starting at row i bounds (G_i,G_{i+1}].
        if (i+1<int(e.size())) {
            F h=sum(e[i+1].edge,-e[i].edge);
            an=sum(an,times(h,norm)); aa=sum(aa,times(h,angle));
        }
    }
    need(norm<.75 && an<1.75 && angle<1 && aa<3.125,"global envelope");
    need(e.back().edge>56 && e.back().edge<58,"cutoff");
    std::printf("norm %.7f %.7f pairing %.7f %.7f edge %.7f\n",
              norm.value(),an.value(),angle.value(),aa.value(),e.back().edge.value());
}

struct Envelope {
    struct Knot { F p,sup,mean,mass; };
    vector<Knot> data;
    F G,J,N;
    Envelope(const Band& b,const Kernel& k,const vector<Slice>& t,const vector<Row>& q) {
        Locations sites(t,b,&k);
        G=irt(k.gmax);
        vector<F> norm(q.size());
        vector<vector<F>> rank(k.C.size(),vector<F>(q.size()));
        // Integrate the joint upper form in y first. Then average that
        // scalar function in the dimensionless pressure pD.
        for (int j=int(q.size())-1;j>=0;--j) {
            Estimates e(sites,q[j],j+1<int(q.size())?&q[j+1]:nullptr);
            J=max(J,e.J); N=max(N,e.neg);
            norm[j]=J;
            for (size_t i=0;i<k.C.size();++i) {
                auto& col=rank[i];
                F prev=j+1<int(q.size())?col[j+1]:F(0);
                col[j]=max(prev,e.rank(k.C[i]));
            }
        }
        auto index=[&](F g) {
            auto p=std::lower_bound(q.begin()+1,q.end(),g,[](const Row& r,F v){return r.edge<v;});
            return size_t(p-q.begin()-1);
        };
        const int parts=128;
        F start=by_down(b.d.a,b.cap), area;
        for (double f=0;f<96;f=f==0?.125:1.026*f) {
            F X=f,S,M;
            for (size_t i=0;i<k.C.size();++i) {
                auto c=k.C[i];
                F r=rank[i][index(times_down(c.speed,X))];
                S=sum(S,times(r,c.dy));
            }
            for (int j=1;j<=parts;++j) {
                double y=double(j)/parts;
                M=sum(M,times2(norm[index(times_down(1-y*y,X))],-7));
            }
            F H=S;
            if (X>start) {
                const auto& a=data.back();
                F d=sum(X,-max(start,a.p));
                area=sum(area,times(d,a.sup));
                H=by(area,plus_down(X,-start));
            }
            data.push_back({X,S,H,M});
        }
    }
    const Knot& at(F p) const {
        auto it=std::upper_bound(data.begin(),data.end(),p,[](F f,const Knot& r){return f<r.p;});
        need(it!=data.begin(),"nonnegative pressure");
        return *std::prev(it);
    }
};


// Cumulative interior mass on a uniform grid in atanh y. A trial p
// lies below c if one grid point makes both mass integrals large
// enough, and above c if one point makes both sufficiently small.
struct Bounds {
    static constexpr int pitch=12, resolution=8;
    vector<Box> product,Y,B;
    Bounds() {
        product.push_back(1);
        for (int j=1;j<=20*(1<<pitch);++j) {
            Box x=double(j)/(1<<pitch);
            Box low=greater(1-dmean*x,x/(exponential(x/acl)-1));
            Box w=greater(x*ratio(5,6),2*x/(1+rt(1+x*ratio(1,10))));
            Box high=lesser(1,x/(exponential(w)-1));
            product.emplace_back(low.a,high.b);
        }
        Box d=decay(2./(1<<resolution)),e=1;
        for (int i=0;i<=20*(1<<resolution);++i) {
            Y.push_back(2*e/(1+e));
            B.push_back(Y.back()*(2-Y.back()));
            e=e*d;
        }
    }
    F low(F g) const {
        if (g>=20) return 0;
        return product[g.integer_up(pitch)].a;
    }
    F high(F g) const {
        if (g>=20) return product.back().b;
        return product[g.integer_down(pitch)].b;
    }
    // U=p D w, i.e. the exterior integral is w/p times this mean.
    F test(bool upper,Box w,F U,int bits) const {
        F total;
        for (int j=0;j<(1<<bits);++j) {
            F l=double(j)/(1<<bits),r=double(j+1)/(1<<bits);
            if (upper) {
                F a=plus_down(2,-times(w.b,l)),b=plus_down(2,-times(w.b,r));
                F v=high(times_down(U,times_down(l,a)));
                total=sum(total,by(v,b));
            } else {
                F a=sum(2,-times_down(w.a,l)),b=sum(2,-times_down(w.a,r));
                F v=low(times(U,times(r,b)));
                total=plus_down(total,by_down(v,a));
            }
        }
        return times2(total,1-bits);
    }
    bool guess(bool upper,F p,const Band& b,Box delta) const {
        F pd=upper?times_down(p,b.d.a):times(p,b.d.b);
        F target=upper?times_down(p,b.a.a):times(p,b.a.b);
        F mass;
        size_t j=0;
        if (upper) {
            while (j+1<B.size()) {
                F z=high(times_down(pd,B[j+1].a));
                mass=sum(mass,times2(z,-resolution));
                if (mass>target) break;
                ++j;
            }
            F n=test(true,Y[j],times_down(pd,Y[j].a),8);
            return times(n,Y[j].b)<=times_down(delta.a,p);
        }
        while (mass<target && j+1<B.size()) {
            F z=low(times(pd,B[j].b));
            mass=plus_down(mass,times2(z,-resolution));
            ++j;
        }
        if (mass<target) return false;
        F n=test(false,Y[j],times(pd,Y[j].b),8);
        return times_down(n,Y[j].a)>=times(delta.b,p);
    }
    F select(bool upper,const Band& b,Box delta) const {
        double p=.0625,q=48;
        need(guess(upper,upper?q:p,b,delta),"comparison pressure bracket");
        for (int j=0;j<16;++j) {
            double v=(p+q)/2;
            if (guess(upper,v,b,delta)==upper) q=v;
            else p=v;
        }
        return upper?F(q):F(p);
    }
    F length(bool upper,const Band& b,Box delta,Box p) const {
        F v=upper?p.b:p.a;
        F pd=upper?times(v,b.d.b):times_down(v,b.d.a);
        size_t i=0,j=Y.size()-1;
        while (i+1<j) {
            auto t=(i+j)/2;
            if (upper) {
                F n=test(false,Y[t],times(pd,Y[t].b),8);
                if (times_down(n,Y[t].a)>=times(delta.b,v)) i=t;
                else j=t;
            } else {
                F n=test(true,Y[t],times_down(pd,Y[t].a),8);
                if (times(n,Y[t].b)<=times_down(delta.a,v)) j=t;
                else i=t;
            }
        }
        if (upper) return Y[i].b;
        need(times(test(true,Y[j],times_down(pd,Y[j].a),8),Y[j].b)<=times_down(delta.a,v),
             "mass radius");
        return Y[j].a;
    }
};
struct Ref {
    Box c,r;
    Ref(const Bounds& w,const Band& g,Box de,Box R) {
        c=Box(w.select(false,g,de),w.select(true,g,de));
        r=Box(w.length(false,g,de,c),min(R.b,w.length(true,g,de,c)));
    }
};

struct Minorant {
    static constexpr int bits=9,n=1<<bits;
    F k;
    array<F,n> y;
    array<F,n+1> pre,post;
    Minorant(const Bounds& v,Box R,Box D,Box a) {
        double lo=0,hi=2;
        auto enough=[&](F t) {
            F m=v.test(true,R,times_down(t,D.a),bits);
            return times(m,sum(1,-R.a))<=times_down(t,a.a);
        };
        need(enough(hi),"comparison at the radius cap");
        for (int i=0;i<12;++i) {
            double c=.5*(lo+hi);
            if (enough(c)) hi=c;
            else lo=c;
        }
        k=hi;
        F minval=1;
        for (int j=0;j<n;++j) {
            F l=double(j)/n,t=double(j+1)/n;
            F g=(k*D.b*t*(2-R.a*t)).b;
            minval=min(minval,by_down(v.low(g),(1-.5*R.a*l).b));
            y[j]=minval;
            pre[j+1]=plus_down(pre[j],times2(minval,-bits));
        }
        need(minval.m>0,"outside weight");
        for (int j=0;j<n;++j)
            post[j+1]=plus_down(post[j],times2(y[n-1-j],-bits));
        need(std::is_sorted(post.begin(),post.end()),"inverse primitive");
    }
    F integral(F l) const {
        int i=l.integer_down(bits);
        return plus_down(pre[i],times_down(y[i],plus_down(l,-double(i)/n)));
    }
    F cap(F cost) const {
        if (cost<=0) return 0;
        int i=int(std::upper_bound(post.begin(),post.end(),cost)-post.begin())-1;
        if (i==n) return 1;
        return min(F(1),sum(double(i)/n,by(sum(cost,-post[i]),y[n-1-i])));
    }
};
struct Outside {
    Box R;
    vector<F> knots,val;
    Outside(const Bounds& v,const Band& b,Box w,int parts):R(w) {
        double t=w.a.value()/2048;
        while (t<1) {
            knots.emplace_back(t);
            t*=1.03125;
        }
        knots.emplace_back(1);
        val.resize(knots.size());
        Box area=b.a/(1-w);
        F first=knots[0];
        auto cut=[&](int i) {return ((parts-i)*b.d.a+i*b.d.b)/parts;};
        for (int i=0;i<parts;++i) {
            Minorant m(v,R,Box(cut(i).a,cut(i+1).b),b.a);
            Box slope=greater(.5,m.k*b.cap/(R*(1-R*first*.5)))/m.y.back();
            F integral=(first*sqrB(slope+rt(first))/(2-R*first)).b;
            val[0]=max(val[0],integral);
            for (size_t j=1;j<knots.size();++j) {
                F l=knots[j-1],u=knots[j];
                Box cost=m.k*lesser(area,b.cap*u/(R*(1-R*u*.5))-sqrB(u));
                F small=m.cap(sum(cost.b,-m.integral(l)));
                F large=m.cap(times2(u,-1));
                Box e=lesser(small,ratio(2,3));
                Box c=greater(large,e*rt(1-e));
                // Exact integral of the majorant (c+t^(3/2))^2/t^2.
                Box contribution=(sqrB(c)*(1/l-1/u)+4*c*(rt(u)-rt(l))+.5*(u*u-l*l))/(2-R*u);
                integral=sum(integral,contribution.b);
                val[j]=max(val[j],integral);
            }
        }
        for (auto& x:val) x=times2(times(w.b,irt(x)),-1);
    }
    F operator()(Box r) const {
        auto it=std::lower_bound(knots.begin(),knots.end(),min(F(1),(r/R).b));
        return val.at(it-knots.begin());
    }
};


// Test all pressures in a contact interval, using the projection of c.
struct Test {
    const Ref& ref;
    const Envelope& A;
    Box de,R,r,j,beta,U;
    Band g;
    F cost,room,K,lower,upper,minus,plus;
    Test(const Ref& f,const Envelope& t,const Outside& T,Box delta,Box radius)
        :ref(f),A(t),de(delta),R(T.R),r(radius),g(de,r) {
        cost=times(A.J,T(r));
        room=(1-rt(.5*R*r)/(2-r)).a;
        j=1-.5*r;
        beta=g.a*(2-R);
        K=times(dmean.b,g.d.b);
        lower=greater(1/g.cap,r/((2-r)*(de+K*r*r))).a;
        upper=lesser(xTail(r)/g.a,(1-r)/(g.a*r*(2-r))).b;
        U=Box((mass(r.a)/r.a*j.a).a,min(F(1),(mass(r.b)/r.b*j.b).b));
        F D=times(A.G,A.J);
        F W=sum(D,min(D,A.N));
        plus=greater(.5*W*r,(D*sqrB((R-r).pos())+.5*W*r*r)/R).b;
        minus=times(W,sum(r.b,-times2(depth(lower),-1)));
        need(room>0 && lower>0,"matrix data");
    }
    F depth(F p) const {
        Box z=p*de*.5;
        Box h=z*(1+.5*z+z*z/6);
        return min(R.a,(2*h/(1+h)).a);
    }
    const Envelope::Knot& knot(F p) const {
        return A.at(times_down(p,g.d.a));
    }
    F observed(F p) const {
        // Opposite monotonicity of the pressure majorant and the weight.
        return times(knot(p).mass,sum(1,-times2(depth(p),-1)));
    }
    F standard() const {
        F e=times(A.G,A.J);
        F v=times(sum(e,min(e,A.N)),sum(r.b,-times2(depth(min(lower,ref.c.a)),-1)));
        return sum(knot(ref.c.a).mean,sum(max(v,plus),by(sqr(cost),room)));
    }
    F factor(F p) const {
        // W - m W^2 <= p delta + r/2 up to the clipped stopping point.
        F m=sum(times(K,p),-.25);
        F y=sum(times(p,de.b),times2(r.b,-1)),h=R.b;
        F d=plus_down(1,-times2(times(m,y),2));
        if (d>0 && times(m,r.b)<.5)
            h=min(h,by(times2(y,1),plus_down(1,irt(d,false))));
        return (h/(r*(2-r))).b;
    }
    F low(Box p) const {
        F l=nonneg((ref.c.a/p.b-1).a);
        F hi=(ref.c.b/p.a-1).b;
        Box q=p*j*de/r;
        F b=times_down(beta.a,p.a);
        F g=nonneg((U-p*K*j*r-q).a);
        auto growth=[&](F x) {
            Box t=x*b;
            return (q.a*(1+b*(1+x)*(1+t*(.5+t/6)))).a;
        };
        if (times_down(plus_down(1,times_down(l,b)),ref.r.a)>r.b) return 0;
        hi=min(hi,((r.b/ref.r.a-1)/b).b);
        if (hi<=0 || hi<l) return 0;
        F gap=max(g,times_down(l,growth(l)));
        if (gap>=1 || gap>sum(U.b,-q.a)) return 0;
        // Locate the maximum of t/max(g, t*growth(t)).  For the
        // crossing search use upper bounds on the chosen polynomial.
        F start=l,stop=hi;
        if (g>0) {
            for (int j=0;j<10;++j) {
                F t=times2(sum(start,stop),-1);
                Box z=b*t;
                if ((t*q.a*(1+b*(1+t)*(1+z*(.5+z/6)))).b<=g) start=t;
                else stop=t;
            }
        }
        F c=by(1,growth(start));
        if (g>0) c=min(c,by(hi,g));
        F factor1=times(irt((R/(r*(2-r))).b),sum(1,-gap));
        F alpha=times(c,min(factor1,irt(factor(times2(p.b,1)))));
        return sum(sum(knot(p.a).mean,minus),by(sqr(sum(cost,times(observed(p.a),alpha))),room));
    }
    F limit(F p) const {
        F net=(Box(.96875)-plus-knot(p).sup).a;
        if (net<=0) return 0;
        F x=irt(times_down(net,room),false);
        if (x<=cost) return 0;
        F o;
        for (int j=0;j<6;++j) {
            F u=(((6-j)*ref.c.a+j*p)/6).a;
            o=sum(o,observed(u));
        }
        return by_down(times_down(6,plus_down(x,-cost)),o);
    }
};

struct Polygon {
    struct Piece { F ql,qr,k; double a,b,c; };
    vector<Piece> mesh;
    F height;
    Polygon(const Test& z,F p,int n) {
        F g=nonneg(sum(times(p,z.g.cap),-1));
        F h=(g/(1+g)).b;
        double top=double(h.integer_up(20))/(1<<20);
        need(h<=top && top<1 && n<=256 && (n&(n-1))==0,"cutoff");
        double prev=top;
        height=by(top,1-top);
        F y=height;
        for (int i=1;i<=n;++i) {
            double u=double(i)/n;
            double w=top*(1-u*u);
            F l=by(w,1-w);
            F s=times(p,1-w);
            F k=(sqrB(Box(prev)-w)/z.factor(s)).a;
            mesh.push_back({l,y,k,l.value(),y.value(),k.value()});
            prev=w; y=l;
        }
        need(prev==0 && !y.m,"end of polygon");
    }
    F certify(F lambda) const {
        F h=height;
        double x=h.value(),scale=lambda.value();
        for (const auto& v:mesh) {
            double d=x-v.a,k=v.c*scale;
            double step=std::min(2*std::sqrt(std::max(0.,k*(x-v.b))),
                                 2*d/(1+std::sqrt(1+std::max(0.,d/k))));
            // These are suggestions only. Check the two heights in
            // integer arithmetic, including the unused constant branch.
            need(h>=v.qr && v.qr>=v.ql,"polygon");
            if (!(step>0)) continue;
            F y=x-.99997*step;
            if (y<v.ql || y>=h) continue;
            F room=min(plus_down(y,-v.ql),plus_down(h,-v.qr));
            F cap=times_down(times2(room,2),times_down(v.k,lambda));
            if (sqr(sum(h,-y))<=cap) { h=y; x=h.value(); }
        }
        return h;
    }
};

struct Positive {
    const Test& z;
    Box p;
    F alpha,low,high,B,gap,q,K;
    bool excluded=false,solved=false;
    // A lower bound on q*(1-(1-s)*exp(-Bs)) at a given s.
    F threshold(F s) const {
        Box t=B*s;
        Box u=t*(1+t*(.5+t/6));
        return (q*(s+u)/(1+u)).a;
    }
    Positive(const Test& x,Box pressure):z(x),p(pressure) {
        Box c=x.de*p*x.j/x.r;
        q=c.a; B=times_down(x.beta.a,p.a);
        gap=nonneg(plus_down(q,-x.U.b));
        low=nonneg((1-x.ref.c.b/p.a).a);
        high=lesser(1-x.ref.c.a/p.b,(x.ref.r.b/x.r.a-1)/B).b;
        F maxgap=(c-x.U+x.K*p*x.r*x.j).b;
        if (high<=0 || low>high || maxgap<=0 || max(gap,threshold(low))>maxgap) {
            excluded=true; return;
        }
        auto impossible=[&](F t) {
            Box u=B*t;
            return threshold(t)>maxgap || (x.r.a*(1+u+u*u*.5)).a>x.ref.r.b;
        };
        if (impossible(high)) {
            F a=low;
            for (int i=0;i<10;++i) {
                F v=times2(sum(a,high),-1);
                if (impossible(v)) high=v;
                else a=v;
            }
        }
        alpha=x.limit(p.a);
        if (alpha<=0) return;
        K=z.factor(p.b);
        F k=by(irt(K),alpha);
        F u=times2(times(times(z.g.cap,p.b),sqr(k)),2);
        auto direct=[&](F t) {
            F need=sum(k,times(u,t));
            F cap=times(t,need);
            return max(gap,threshold(t))>cap;
        };
        if (direct(high)) { solved=true; return; }
        F v,w=high;
        for (int j=0;j<16;++j) {
            F t=times2(sum(v,w),-1);
            if (direct(t)) v=t;
            else w=t;
        }
        low=max(low,v);
    }
    bool verify(int n) const {
        if (excluded || solved) return true;
        if (alpha<=0 || low<=0) return false;
        Polygon P(z,p.b,n);
        F end=high;
        for (double b=.32;b<1.e6;b*=1.55) {
            F lambda=times(K,b);
            F H=P.certify(lambda);
            auto expense=[&](F t) {return sum(H,times(lambda,sqr(by(t,alpha))));};
            if (expense(end)<gap) return true;
            auto good=[&](F t){return threshold(t)>expense(t);};
            if (!good(end)) continue;
            if (good(low)) return true;
            // Close [s,end] by concavity of the exact lower function.
            F t=low;
            for (int iter=0;iter<9;++iter) {
                F u=times2(plus_down(t,end),-1);
                if (good(u)) end=u;
                else t=u;
            }
        }
        return false;
    }
};


// A different collection of parameter rectangles, approaching the
// lower endpoints from the right.
struct Tables {
    vector<Slice> t=slices(112);
    vector<Row> q=rows(36,false);
    Bounds v;
    std::map<double,Kernel> kernels;
    std::map<array<double,3>,Envelope> entries;
    const Envelope& get(Box delta,Box r) {
        Box x=xTail(r);
        int bits=x.b<3.5?4:x.b<6?3:x.b<10?2:1;
        double X=double(x.b.integer_up(bits))/(1<<bits);
        double low=max(0.,X-2./(1<<bits));
        need(x.a>=low && x.b<=X,"kernel bin");
        double a=double(delta.a.integer_down(2))/4;
        double b=min(1.6875,double(delta.b.integer_up(2))/4);
        if (delta.b<.0625) b=.0625;
        if (delta.b<.125 && delta.b>=.0625) b=.125;
        need(a<=delta.a && delta.b<=b,"mass bin");
        array<double,3> key{X,a,b};
        Box y0=2/(1+exponential(2*Box(X))),y1=2/(1+exponential(2*Box(low)));
        y1.b=min(y1.b,rad(b,cshift(b)).b);
        need(y0.a<=r.a && y1.b>=r.b,"bin size");
        auto hit=entries.find(key);
        if (hit!=entries.end()) return hit->second;
        auto& k=kernels.try_emplace(X,X).first->second;
        Band group(Box(a,b),Box(y0.a,y1.b));
        return entries.try_emplace(key,group,k,t,q).first->second;
    }
};
struct Cover {
    long long slabs=0,boxes=0,pieces[2]{},polygons=0,bad=0;
    F highest[2]{};
    void point(int i, F z, Box p,const Test& trial) {
        if (i<2) highest[i]=max(highest[i],z);
        if (z<0 || z>.96875) {
            if (++bad<=10) std::fprintf(stderr,"failed %d d %.6g r %.7g p %.5g score %.7g\n",i,
                trial.de.a.value(),trial.r.a.value(),p.a.value(),z.value());
        }
    }
    void interval(Tables& t,Box d,double rdiv,double pdiv,int n) {
        Box a=cshift(d),R=rad(d,a);
        F floor=(d/(ratio(4,3)*(1+d+2*a)+.5*d)).a;
        Band b(d,Box(floor,R.b));
        Ref f(t.v,b,d,R);
        Outside T(t.v,b,R,7);
        ++slabs;
        need(floor>0 && floor<R.b,"tail coverage");
        for (F end=R.b;end>floor;) {
            F start=max(floor,by(end,end>.65?1+(rdiv-1)/2:rdiv));
            Box r(start,end);
            need(end>start,"radius subdivision");
            ++boxes;
            const auto& H=t.get(d,r);
            Test z(f,H,T,d,r);
            point(0,z.standard(),f.c,z);
            auto visit=[&](int which,F l,F h) {
                if (l>h) return;
                need(l>0,"positive pressure");
                do {
                    F u=max(l,by(h,pdiv));
                    need(u<h || h<=l,"pressure subdivision");
                    Box p(u,h);
                    if (which==0) point(1,z.low(p),p,z);
                    else {
                        Positive test(z,p);
                        if (!test.excluded && !test.solved) ++polygons;
                        if (!test.verify(n)) point(2,1,p,z);
                    }
                    ++pieces[which];
                    h=u;
                } while (h>l);
            };
            if (r.b>=f.r.a) visit(0,z.lower,f.c.b);
            if (r.a<=f.r.b) visit(1,f.c.a,z.upper);
            end=start;
        }
    }
    void show(int i) const {
        std::printf("%d %lld %lld %lld %lld %lld %lld %.8f %.8f\n",i,slabs,boxes,
                    pieces[0],pieces[1],polygons,bad,highest[0].value(),highest[1].value());
        std::fflush(stdout);
    }
};


void cover_all() {
    Tables t;
    globalTable(slices(224));
    F cut[]={0x1p-47,0x1p-29,0x1p-17,0x1p-10,0x1p-6,.125,.5,1,ratio(5,3).b};
    for (int i=7;i>=0;--i) {
        double step=i<2?1.1875:i==2?1.09375:i==3?1.046875:1.03125;
        double space=i<2?1.125:i==2?1.09375:i==3?1.046875:1.03125;
        double press=i<2?1.15625:i==2?1.09375:i==3?1.0625:1.03125;
        Cover test;
        for (F r=cut[i+1];r>cut[i];) {
            F v=max(cut[i],by_down(r,step));
            need(v<r,"mass partition");
            test.interval(t,Box(v,r),space,press,64);
            r=v;
        }
        test.show(i);
        need(test.bad==0,"unsuccessful enclosure");
    }
    std::printf("kernels %zu forms %zu\n",t.kernels.size(),t.entries.size());
}

// Optional endpoint checks against exact fractions and high precision balls.
void probe() {
    double x,y;
    while (std::scanf("%la%la",&x,&y)==2) {
        need(y>0,"probe divisor");
        Box a=x,b=y;
        auto show=[](Box z) {std::printf(" %a %a",z.a.value(),z.b.value());};
        show(a+b); show(a-b); show(a*b); show(a/b); show(rt(b));
        show(logB(b)); show(exponential(lesser(10,greater(-10,a))));
        std::printf("\n");
    }
}
}
int main(int argc,char** argv) {
    if (argc==2 && std::strcmp(argv[1],"--probe")==0) probe();
    else {
        need(argc==1,"unexpected arguments");
        cover_all();
    }
}
