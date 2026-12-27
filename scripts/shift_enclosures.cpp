// Enclosures for the moving observation in the displaced cubic.
// Build in the project root with the flags given by the Python driver.
#include <algorithm>
#include <array>
#include <cfloat>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <vector>

#ifdef __FAST_MATH__
#error "Requires strict IEEE operations"
#endif

namespace {
using std::abs;
using std::max;
using std::min;
using std::vector;
using std::array;
using Real = double;
static_assert(std::numeric_limits<Real>::is_iec559 && FLT_EVAL_METHOD == 0);
static_assert(DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024);
void check(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

// Each enclosure absorbs rounding of both the operation and the expansion.
// The second term covers subnormal results and cancellation.
inline Real lo(Real x) { return (x-0x1p-50*abs(x))-0x1p-200; }
inline Real hi(Real x) { return (x+0x1p-50*abs(x))+0x1p-200; }
inline Real pos(Real x) { return max(Real(0),x); }
inline Real add(Real a, Real b) { return hi(a+b); }
inline Real mul(Real a, Real b) { return hi(a*b); }
inline Real sq(Real a) { return mul(a,a); }
inline Real divup(Real a, Real b) { check(b>0,"divisor"); return hi(a/b); }
inline Real srt(Real a) { check(a>=0,"sqrt"); return hi(std::sqrt(a)); }
struct I {
    Real l, h;
    I(Real x=0) : l(x),h(x) {}
    I(Real a,Real b) : l(a),h(b) {
        check(a<=b && std::isfinite(a) && std::isfinite(b),"invalid range");
    }
    I positive() const { return {pos(l),pos(h)}; }
};
inline I operator+(I a,I b) { return {lo(a.l+b.l),hi(a.h+b.h)}; }
inline I operator-(I a,I b) { return {lo(a.l-b.h),hi(a.h-b.l)}; }
inline I operator-(I a) { return {-a.h,-a.l}; }
inline I operator*(I a,I b) {
    Real x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,w=a.h*b.h;
    return {lo(min(min(x,y),min(z,w))),hi(max(max(x,y),max(z,w)))};
}
inline I operator*(I a,Real b) {
    if (b>=0) return {lo(a.l*b),hi(a.h*b)};
    return {lo(a.h*b),hi(a.l*b)};
}
inline I operator*(Real b,I a) { return a*b; }
inline I operator/(I a,I b) {
    check(b.l>0,"nonpositive denominator");
    return a*I(lo(1/b.h),hi(1/b.l));
}
inline I hull(I a,I b) { return {min(a.l,b.l),max(a.h,b.h)}; }
inline I root(I a) { return {pos(lo(std::sqrt(pos(a.l)))),srt(a.h)}; }
inline I square(I a) { return (a*a).positive(); }
inline I mn(I a,I b) { return {min(a.l,b.l),min(a.h,b.h)}; }
inline I mx(I a,I b) { return {max(a.l,b.l),max(a.h,b.h)}; }
inline I frac(int x,int y) { return I(x)/y; }

I expm(I x) {
    int k=0;
    while (max(-x.l,x.h)>.5) { x=x*.5; ++k; }
    I p=1;
    for (int j=18;j>=2;--j) p=1+x*p/j;
    p=x*(p+I(-0x1p-65,0x1p-65));
    while (k--) p=p*(2+p);
    return p;
}
I ex(I x) {
    if (x.h<=-.5) return 1/(1+expm(-x));
    return 1+expm(x);
}
I logunit(I x) {
    I r=(x-1)/(x+1);
    check(max(abs(r.l),abs(r.h))<.34,"log reduction");
    I s=square(r),p=0;
    for (int j=19;j>=0;--j) p=frac(1,2*j+1)+s*p;
    return 2*r*(p+I(-0x1p-64,0x1p-64));
}
I logarithm(Real x) {
    check(x>0,"log argument");
    int k=std::ilogb(x);
    static const I L=logunit(2);
    return k*L+logunit(std::ldexp(x,-k));
}
I lg(I x) { return hull(logarithm(x.l),logarithm(x.h)); }
I atanh1(I z) { return .5*lg((1+z)/(1-z)); }
I asinh1(I z) { return lg(z+root(1+square(z))); }
I ath_tail(I r) { return .5*lg((2-r)/r); }
I gc(I r) {
    // -2 log(1-r/2), also accurate at r close to zero.
    if (r.h<.25) {
        I p=0;
        for (int i=19;i>=1;--i) p=frac(1,i)+p*r*.5;
        return r*(p+I(0,0x1p-59));
    }
    return -2*lg(1-.5*r);
}

const I K=frac(29,40)*root(10)-.5;  // low level in units of the fold separation
const I mmin=frac(525,1000),mmax=frac(526,1000);
const I M0=frac(525,1000);           // upper bound E[D_t]/D
const I Vmin=frac(105,1000), Jplus=frac(23,1000);
const I AL=mmin/(mmin+Jplus);
const I speed_err=Vmin/mmin;
const I abs_a=frac(45,100);
const I Dmax=(1+2*abs_a+root(1+4*abs_a))*.5;
I shift_top(I t,I a) { return (t+2*a+root(square(t)+4*a*t))*.5; }
I shift_bottom(I t,I a,I z) {
    // Increasing in t,a,z. Use its positive root at endpoints.
    I s=t+a*(z-1/z);
    return (s+root(square(s)+4*t*a/z))*.5;
}
I tailmax(I delta,I a) {
    return 2/(1+root(1+4*a/delta));
}
I mass_offset(I delta) { return (K-delta)*.25; }
I ceiling(I delta) { return (1+.5*(K+delta))*frac(4,3); }

// All t-endpoints in the variation quadrature are dyadic.
// Bisection encloses the root of (q-1)^2(q+2)=4t.
I qroot(Real t) {
    if (t<=0) return 1;
    if (t>=1) return 2;
    Real a=1,b=2;
    for (int k=0;k<48;++k) {
        Real u=(a+b)*.5;
        I v=square(I(u)-1)*(2+I(u))-4*I(t);
        if (v.l>0) b=u;
        else if (v.h<0) a=u;
        else break;
    }
    return {a,b};
}
I weight(Real t) {
    I a=frac(3,50)*root(10);
    return root(10)/7*(1/(qroot(t)+a)+1/(qroot(1-t)-a));
}
I slope(Real t) {
    I a=frac(3,50)*root(10);
    I q=qroot(t),u=qroot(1-t);
    return 1/((square(u)-1)*square(u-a))-1/((square(q)-1)*square(q+a));
}
struct Tile {
    I t,n;
    bool plus;
};
vector<Tile> variation(int n) {
    Real a=.25,b=.5;
    for (int i=0;i<32;++i) {
        Real c=.5*(a+b);
        auto s=slope(c);
        if (s.l>0) b=c;
        else if (s.h<0) a=c;
        else break;
    }
    check(b-a<1.e-8 && slope(a).h<0 && slope(b).l>0,"minimum");
    I a0=frac(3,50)*root(10);
    I wmin=root(10)/7*(1/(hull(qroot(a),qroot(b))+a0)+1/(hull(qroot(1-a),qroot(1-b))-a0));
    check(mmin.h<wmin.l && wmin.h<mmax.l,"cubic speed");
    vector<Tile> out;
    auto add_side=[&](bool positive) {
        Real x=positive?1:0;
        I f=weight(x);
        for (int i=1;i<=n;++i) {
            Real u=Real(i)/n;
            Real y=positive?1-(1-b)*u*u:a*(u*u)*(u*u);
            if (i==n) y=positive?b:a;
            y=1-(1-y);
            check(y>0 && y<1 && (positive?y<x:y>x) && (1-(1-y)==y),"abscissa");
            I g=weight(y);
            I v=(f-g).positive();
            if (i==n) v.h=(f-wmin).h;
            I t=hull(x,y);
            if (i==n) t=hull(t,I(a,b));
            out.push_back({t,v,positive});
            x=y; f=g;
        }
    };
    add_side(false); add_side(true);
    return out;
}

// Green function r(min) b(max) with r'(0)=b(X)=0.  The index grid
// includes all endpoints and X is rounded up before making the grid.
struct Span { int a,b; };
struct Point {
    I u,v;             // r or b and its outward derivative
};
struct Cell {
    Real dy, Bmin, G, b, distance;
};
struct Green {
    struct Knot { I R,L,Y; Real G; };
    int n;
    Real step,X;
    vector<Knot> value;
    vector<Cell> cells;
    Real greatest=0;

    Green(Real end,int scale,int subdivisions,int other) {
        step=1./scale;
        n=int(std::ceil(end*scale));
        X=n*step;
        check(X>=end && step<=1./32 && X<=20,"Green mesh");
        value.resize(n+1);
        vector<I> B(n+1);
        I f=1,mult=ex(-2*step);
        for (int j=0;j<=n;++j) {
            I y=2*f/(1+f);
            value[j].Y=y;
            B[j]=y*(2-y);
            f=f*mult;
        }
        auto advance=[&](Point p,int j) {
            I w=hull(B[j],B[j+1]);
            I t=square(step)*w;
            // Positive series for cosh and sinh divided by the argument.
            I C=1+t*.5+square(t)*I(0,1./16);
            I S=step*(1+t/6+square(t)*I(0,1./64));
            return Point{p.u*C+p.v*S,p.v*C+p.u*S*w};
        };
        Point curr{1,0};
        for (int j=0;j<=n;++j) {
            value[j].R=curr.u;
            if (j<n) curr=advance(curr,j);
        }
        curr=Point{0,1/curr.u};
        for (int j=n;j>=0;--j) {
            auto &v=value[j];
            v.L=curr.u.positive();
            v.G=(v.R*v.L).h;
            if (j>0) curr=advance(curr,j-1);
        }
        int stride=max(1,n/subdivisions);
        for (int i=0;i<n;i+=stride) {
            Span u{i,min(n,i+stride)};
            I y0=value[i].Y,y1=value[u.b].Y;
            Cell c{(y0-y1).h,B[u.b].l,diag(u),value[i].L.h,0};
            Real maxd=0;
            // Norm squared of an evaluation difference is also <= |s-t|.
            int dx=max(1,n/other);
            for (int j=0;j<n;j+=dx) {
                Span v{j,min(n,j+dx)};
                Real d1=max(u.b-v.a,v.b-u.a)*step;
                Real d2=(I(c.G)+diag(v)-2*I(below(u,v))).h;
                maxd=max(maxd,min(d1,d2));
            }
            c.distance=srt(maxd);
            cells.push_back(c);
            greatest=max(greatest,c.G);
        }
    }
    Span span(I u) const {
        int a=int(std::floor(pos(u.l)/step)), b=int(std::ceil(pos(u.h)/step));
        check(a<=b && a<=n,"observation location");
        return {a,min(n,b)};
    }
    Real diag(Span u) const {
        Real g=0;
        for (int j=u.a;j<=u.b;++j) g=max(g,value[j].G);
        // The derivative of the diagonal has absolute value at most one.
        return min(X,add(g,step*.5));
    }
    Real below(Span u,Span v) const {
        return pos((value[min(u.a,v.a)].R*value[max(u.b,v.b)].L).l);
    }
    I left(Span u) const { return {value[u.a].R.l,value[u.b].R.h}; }
};

struct MeshPoint {
    I ell,v,A;
    Real G;  // upper bound for g corresponding to this ell
};
MeshPoint mesh(Real e) {
    if (e==0) return {0,0,{(.5*AL).l,(.5+speed_err/8).h},0};
    I v=1/expm(e), ell=e, x=1/ell-v;
    I gap=lg(1+x/v)-ell*x;
    I gh=ell+speed_err*gap;
    I A0=v*(1+v)*ell-v;
    return {ell,v,I((AL*A0).l,(v*(1+v)*gh-v).h),gh.h};
}
vector<MeshPoint> mesh_list(int n,int top) {
    vector<MeshPoint> out;
    for (int k=0;k<=n*top;++k) {
        MeshPoint M=mesh(Real(k)/n);
        check(out.empty() || M.G>out.back().G,"mesh not sorted");
        out.push_back(M);
    }
    return out;
}

struct Obs {
    I n,x; bool plus;
    Real G,L1,L2,Rhi,Gmin;
};
struct Layout {
    Real Dlo,Dhi,Zlo,Zhi,alo,ahi,cap;
};
Layout layout(I delta,I r) {
    I a=mass_offset(delta), z=1-r;
    check(a.l>0 && z.l>0,"layout");
    return {max(1.,shift_bottom(1,a.l,z.l).l),shift_top(1,a.h).h,
            z.l,z.h,a.l,a.h,ceiling(delta).h};
}
struct Geometry {
    vector<Obs> obs;
    Real G0,R0,R1,S0;
    I ds1=0,ds2=0;
    Geometry(const vector<Tile>& tiles,const Layout& d,const Green *green) {
        Real a=d.ahi;
        auto span_of=[&](I t,I x) {
            Real l=(I(d.alo)/(I(d.alo)/d.Zlo+I(x.h)*d.Dhi)).l;
            Real low=atanh1(l).l, high=green->X;
            if (t.l>0) {
                high=min(high,(.5*asinh1(2*I(a)/t.l)).h);
                I f=mx(1,I(d.Dhi)*x.h/t.l);
                high=min(high,lg(root(f)+root((f-1).positive())).h);
            }
            return green->span(I(low,high));
        };
        Span base{0,0};
        if (green) {
            base=span_of(1,1);
            G0=green->diag(base);
            R0=green->left(base).l; R1=green->left(base).h;
        } else {
            G0=frac(1387,1000).h;
            R0=R1=0;
        }
        S0=srt(G0);
        for (auto piece:tiles) {
            I t=piece.t;
            Real xl=max(t.l,(shift_bottom(t.l,d.alo,d.Zlo)/d.Dhi).l);
            Real xh=min((1-(1-I(t.h))/d.Dhi).h,(shift_top(t.h,a)/d.Dlo).h);
            if (d.Zhi<1)
                xh=min(xh,(I(t.h)/((1-I(d.Zhi))*(1+I(d.Zhi))*d.Dlo)).h);
            I x(xl,min(1.,xh));
            Real G,R=0,Gmin=0,H1,H2;
            if (green) {
                Span current=span_of(t,x);
                G=green->diag(current);
                R=green->left(current).h;
                Gmin=green->below(base,current);
                H1=mul(srt(G),piece.n.h); H2=mul(G,piece.n.h);
            } else if (t.l>0) {
                I v=.5*asinh1(2*abs_a/t.l);
                G=max(G0,(v+2*lg(1+ex(-2*v))).h);
                H1=mul(srt(G),piece.n.h); H2=mul(G,piece.n.h);
            } else {
                // Integrate G <= 1.4 + log(2/t)/2 by parts on [0,u].
                I u=t.h;
                H2=(frac(37,100)*root(u)*(frac(24,10)+.5*lg(2/u))).h;
                H1=srt(mul(piece.n.h,H2));
                G=0;
            }
            if (piece.plus) {
                I v=I(a)*(1-t)/t;
                check(v.h<.72,"observation increment");
                ds1=ds1+piece.n*root(v.positive());
                ds2=ds2+piece.n*v;
            }
            obs.push_back({piece.n,x,piece.plus,G,H1,H2,R,Gmin});
        }
    }
};

Real phi(const MeshPoint& k, Real x, bool upper) {
    I A=k.ell.l==0?1-I(x):k.v*(1-I(x))/(k.v+x);
    return upper?min(1.,A.h):pos(A.l);
}
struct Response {
    Real J,neg,P,Q,L,H;
};
Response response(const Geometry& g,const MeshPoint& k,const MeshPoint *next) {
    Real a=k.A.h, b=next?pos(next->A.l):0;
    Real md=mmin.l, Mu=(mmax+Vmin).h;
    struct Mass { Real p,n; };
    vector<Mass> coeff;
    coeff.reserve(g.obs.size());
    for (auto &s:g.obs) {
        Real u=phi(k,s.x.l,true), l=next?phi(*next,s.x.h,false):0;
        if (s.plus) {
            md=lo(md+lo(s.n.l*l));
            Mu=add(Mu,mul(s.n.h,u));
            coeff.push_back({u,0});
        } else {
            md=lo(md+lo(s.n.l*lo(1-u)));
            coeff.push_back({pos(hi(a-l)),pos(hi(u-b))});
        }
    }
    Real A=divup(a,md), beta=mul(mmax.h,A), small=lo(lo(mmin.l*b)/Mu);
    Real B1=mul(g.ds1.h,A), B2=mul(g.ds2.h,A);
    Real pm=beta,nm=0,pr=mul(beta,g.R1),nr=0;
    Real pn=mul(beta,g.S0),nn=0,h=mul(beta,g.G0);
    for (size_t j=0;j<g.obs.size();++j) {
        auto &s=g.obs[j];
        Real p=divup(coeff[j].p,md),n=divup(coeff[j].n,md);
        Real pp=mul(p,s.n.h),qq=mul(n,s.n.h);
        coeff[j].n=qq;
        pm=add(pm,pp); nm=add(nm,qq);
        pn=add(pn,mul(p,s.L1)); nn=add(nn,mul(n,s.L1));
        pr=add(pr,mul(pp,s.Rhi)); nr=add(nr,mul(qq,s.Rhi));
        h=add(h,mul(add(p,n),s.L2));
    }
    Real J=add(srt(add(sq(pn),sq(nn))),B1);
    Real neg=h;
    if (g.R0>0) {
        Real correction=0;
        for (size_t j=0;j<g.obs.size();++j) {
            const auto &s=g.obs[j];
            Real f=pos((I(nm)*s.G-2*I(small)*s.Gmin).h);
            correction=add(correction,mul(f,coeff[j].n));
        }
        J=min(J,root(square(pn)+square(B1)+correction+2*(I(pm)+nm)*B2).h);
        // G(s,x) <= r(s)/r(h) G(h,x). For the displacement term
        // exp(ds)-1 <= 1.5 ds on ds<=0.72.
        Real v=(I(nr)/g.R0-small).h;
        neg=min(add(mul(pos(v),g.G0),B2),mul(pos(add(v,mul(1.5,B2))),g.G0));
    }
    return {J,neg,pm,pr,B2,add(h,B2)};
}

// For g>G_i the logarithmic coordinate is at least ell_i.
// Upper bounds are nonincreasing suffix maxima, with constant last bin.
enum {J,N,P,Q,L,H,EFF,number};
using Values=array<Real,number>;
struct UpperTable {
    vector<Real> edge;
    vector<Values> bound;
    vector<array<I,number>> area;
    UpperTable(const Geometry& geo,const vector<MeshPoint>& m,Real minDistance=1) {
        int n=int(m.size());
        edge.resize(n); bound.resize(n); area.resize(n);
        Values row{};
        for (int i=n-1;i>=0;--i) {
            auto w=response(geo,m[i],i==n-1?nullptr:&m[i+1]);
            Values v{w.J,w.neg,w.P,w.Q,w.L,w.H,add(w.J,divup(w.neg,minDistance))};
            for (int j=0;j<number;++j) row[j]=max(row[j],v[j]);
            edge[i]=m[i].G;
            bound[i]=row;
        }
        for (int i=1;i<n;++i)
            for (int j=0;j<number;++j)
                area[i][j]=area[i-1][j]+(I(edge[i])-edge[i-1])*bound[i-1][j];
    }
    int bin(Real x) const {
        auto p=std::lower_bound(edge.begin()+1,edge.end(),x);
        return int(p-edge.begin())-1;
    }
    Values mean(Real start,Real stop) const {
        int i=bin(start),k=bin(stop);
        Values v=bound[i];
        if (start>=stop || i==k) return v;
        for (int j=0;j<number;++j) {
            I z=area[k][j]-area[i][j]+(I(stop)-edge[k])*bound[k][j]
                -(I(start)-edge[i])*bound[i][j];
            v[j]=min(v[j],(z/(I(stop)-start)).h);
        }
        return v;
    }
};

// The half-line estimate for very small floors.
void halfline(int n,int steps) {
    vector<Tile> tiles=variation(n);
    auto m=mesh_list(steps,48);
    Layout d{frac(133,100).l,Dmax.h,frac(999,1000).l,1,frac(448,1000).l,abs_a.h,frac(254,100).h};
    Geometry geo(tiles,d,nullptr);
    UpperTable tab(geo,m);
    // Beyond this cut the proof uses an elementary exponential tail.
    check(tab.edge.back()>56 && tab.edge.back()<57,"envelope cutoff");
    check(tab.bound[0][J]<.75 && tab.area.back()[J].h<1.75,"half-line norm");
    check(tab.bound[0][H]<1 && tab.area.back()[H].h<3.125,"half-line pairing");
    for (int j:{J,H}) {
        std::printf("envelope %d %.9f %.9f %.9f %.9f\n",j,tab.bound[0][j],
                     tab.area.back()[j].h,tab.edge.back(),tab.bound.back()[j]);
    }
}

struct Interior {
    Real g0,gmax,Jmax,Nmax;
    vector<Real> cut,lower,upper;
    static constexpr int ns=256;
    struct Prefix { array<Real,ns+1> one,Y; };
    vector<Prefix> sums;
    Interior(const Geometry& geo,const Green& green,const vector<MeshPoint>& mesh,
             const Layout& d,Real factor) {
        Real minDistance=1;
        for (auto &c:green.cells) minDistance=min(minDistance,c.distance);
        UpperTable table(geo,mesh,minDistance);
        Jmax=table.bound[0][J]; Nmax=table.bound[0][N];
        gmax=srt(green.greatest);
        g0=lo(d.Dlo/d.cap);
        for (Real g=0;g<=100;g=g==0?.125:g*factor) {
            cut.push_back(g);
            Real v=0,w=0;
            for (auto &c:green.cells) {
                auto term=[&](const Values& z) {
                    Real cross=min({mul(z[J],srt(c.G)),add(z[L],mul(z[P],c.G)),
                                    add(z[L],mul(z[Q],c.b))});
                    Real linear=min(add(mul(z[J],c.distance),z[N]),mul(z[EFF],c.distance));
                    return mul(c.dy,add(linear,cross));
                };
                Real right=pos(lo(c.Bmin*g));
                Real left=pos(lo(c.Bmin*g0));
                w=add(w,term(table.bound[table.bin(right)]));
                v=add(v,term(table.mean(left,max(left,right))));
            }
            upper.push_back(w); lower.push_back(v);
            Prefix sum;
            sum.one[0]=0;
            sum.Y[ns]=0;
            array<Real,ns> b;
            for (int j=1;j<=ns;++j) {
                Real t=Real(j)/ns;
                b[j-1]=table.bound[table.bin(pos(lo((1-t*t)*g)))][J];
                sum.one[j]=add(sum.one[j-1],b[j-1]/ns);
            }
            for (int j=ns-1;j>=0;--j) {
                Real y=1-(Real(j)+.5)/ns;
                sum.Y[j]=add(sum.Y[j+1],mul(b[j]/ns,y));
            }
            sums.push_back(sum);
        }
    }
    Real initial(Real g,Real W) const {
        auto it=std::upper_bound(cut.begin(),cut.end(),g);
        check(it!=cut.begin(),"pressure lookup");
        auto &s=sums[it-cut.begin()-1];
        if (W<=0) return s.one[ns];
        int k=std::clamp(int((1-W)*ns+.5),0,ns);
        return add(s.one[k],divup(s.Y[k],W));
    }
    Real get(const vector<Real>& a,Real g) const {
        auto it=std::upper_bound(cut.begin(),cut.end(),g);
        check(it!=cut.begin(),"interior pressure");
        return a[it-cut.begin()-1];
    }
};

// The decreasing dimensionless pressure product b(g)=pBV where g=pBD.
// A lower bound is given by the larger of Jensen and the logarithmic
// mean bound. The upper bound uses log(1+x(exp(l)-1))-x*l <= l^2/8.
struct Product {
    int n;
    vector<I> values;
    explicit Product(int subdivisions):n(subdivisions) {
        values.emplace_back(1);
        for (int j=1;j<=24*n;++j) {
            I g=frac(j,n);
            I u=mx(g/(1+speed_err),2*g/(1+root(1+speed_err*g*.5)));
            values.emplace_back(max((1-M0*g).l,(g/expm(g/AL)).l),
                                min(1.,(g/expm(u)).h));
        }
    }
    Real low(Real g) const {
        if (g<=0) return 1;
        if (g>=24) return 0;
        return values[int(std::ceil(g*n))].l;
    }
    Real high(Real g) const {
        if (g<=0) return 1;
        if (g>=24) return values.back().h;
        return values[int(std::floor(g*n))].h;
    }
    // Mean of p times the exterior mass density, using endpoint
    // monotonicity separately for b and for 1/(1-Y/2).
    I outer(Real k,I w,int parts) const {
        I sum=0;
        for (int j=0;j<parts;++j) {
            I t0=frac(j,parts),t1=frac(j+1,parts);
            I a=2-w*t1, b=2-w*t0;
            Real left=high((I(k)*t0*b).l);
            Real right=low((I(k)*t1*a).h);
            sum=sum+I(pos(lo((2*right)/b.h)),hi((2*left)/a.l));
        }
        return sum/parts;
    }
    // Lower or upper bound on W with F(p,W)=delta, clipped at one.
    Real radius(Real p,Real d,Real delta,bool upper,int parts) const {
        I z=I(p)*delta;
        Real left=0,right=min(1.,4*z.h);
        auto test=[&](Real w) {
            I k=I(p)*w*d;
            I err=outer(upper?k.h:k.l,w,parts)*w-z;
            return upper?err.l>=0:err.h<=0;
        };
        if (upper) {
            if (!test(right)) right=1;
        } else if (test(right)) return right;
        for (int j=0;j<12;++j) {
            Real c=(left+right)*.5;
            if (test(c)==upper) right=c;
            else left=c;
        }
        return upper?right:left;
    }
    // Test the interior constraint at a single pressure. Only an
    // inequality in the requested direction is used.
    bool trial(Real p,I delta,const Layout& d,bool upper,int parts) const {
        Real a=upper?d.alo:d.ahi, D=upper?d.Dlo:d.Dhi;
        Real w=radius(p,D,upper?delta.l:delta.h,!upper,parts);
        if (w>=1) return upper;
        check(w>0,"positive radius");
        I x=ath_tail(w);
        I E=1,s=ex((-2*x)/parts),sum=0;
        for (int i=0;i<parts;++i) {
            if (upper) E=E*s;
            I g=4*(I(p)*D)*E/square(1+E);
            sum=sum+(upper?high(g.l):low(g.h));
            if (!upper) E=E*s;
        }
        I err=sum*x/parts-I(p)*a;
        return upper?err.h<=0:err.l>=0;
    }
    Real pressure(I delta,const Layout& d,bool upper,int parts) const {
        Real x=.0625,y=1;
        check(trial(x,delta,d,false,parts),"reference lower bracket");
        while (!trial(y,delta,d,true,parts)) {
            y*=2; check(y<=128,"reference upper bracket");
        }
        for (int j=0;j<13;++j) {
            Real p=(x+y)*.5;
            if (trial(p,delta,d,upper,parts)==upper) y=p;
            else x=p;
        }
        return upper?y:x;
    }
};
struct Reference {
    I c,r;
    Reference(const Product& v,I delta,const Layout& d,I R,int parts) {
        c=I(v.pressure(delta,d,false,parts),v.pressure(delta,d,true,parts));
        r=I(v.radius(c.l,d.Dlo,delta.l,false,parts),
            min(R.h,v.radius(c.h,d.Dhi,delta.h,true,parts)));
    }
};

// Q in the text is stored in scaled coordinates, multiplied by k/R.
// Both orientations of partial integration have lower sums.
struct Density {
    int n;
    vector<Real> q,before,after;
    Real k;
    Density(const Product& v,I R,I a,I D,int count):n(count) {
        // P <= k/R when F(k/R,R) <= delta.
        auto test=[&](Real c) {
            I m=v.outer((I(c)*D.l).l,R,n);
            return (m*(1-R)-a*c).h<=0;
        };
        Real l=0,h=4;
        check(test(h),"cap pressure");
        for (int i=0;i<16;++i) {
            Real c=(l+h)*.5;
            if (test(c)) h=c;
            else l=c;
        }
        k=h;
        q.resize(n); before.resize(n+1); after.resize(n+1);
        Real bottom=1;
        for (int j=0;j<n;++j) {
            I u=frac(j+1,n),t=frac(j,n);
            Real b=v.low((I(k)*D*u*(2-R*u)).h);
            bottom=min(bottom,(b/(1-R*t*.5)).l);
            q[j]=bottom;
            before[j+1]=lo(before[j]+lo(q[j]/n));
        }
        for (int j=n-1;j>=0;--j) after[j]=lo(after[j+1]+lo(q[j]/n));
        check(bottom>0 && std::is_sorted(after.rbegin(),after.rend()),"positive tail");
    }
    Real prefix(Real y) const {
        if (y>=1) return before[n];
        check((n&(n-1))==0,"dyadic primitive mesh");
        int i=int(std::floor(y*n));
        return pos((I(before[i])+(I(y)-frac(i,n))*q[i]).l);
    }
    Real inverse(Real t) const {
        if (t<=0) return 0;
        auto iter=std::upper_bound(after.rbegin(),after.rend(),t);
        int j=int(iter-after.rbegin());
        if (j>n) return 1;
        check(j>=1,"inverse range");
        return min(1.,(frac(j-1,n)+(I(t)-after[n-j+1])/q[n-j]).h);
    }
};
struct Extent {
    vector<Real> grid,cumulative;
    Extent(const Product& v,I delta,const Layout& d,I R,int divisions,int n,Real factor) {
        I a=mass_offset(delta);
        Real t0=R.l/8192;
        grid.push_back(t0);
        while (grid.back()<1) grid.push_back(min(1.,grid.back()*factor));
        cumulative.resize(grid.size());
        for (int i=0;i<divisions;++i) {
            auto cut=[&](int j) {
                return ((divisions-j)*I(d.Dlo)+j*I(d.Dhi))/divisions;
            };
            Density f(v,R,a,I(cut(i).l,cut(i+1).h),n);
            I k=f.k;
            Real b= (mx(.5,k*d.cap/(R*(1-.5*R*t0)))/f.q.back()).h;
            I val=t0*square(I(b)+root(t0))/(2-R*t0);
            cumulative[0]=max(cumulative[0],val.h);
            for (size_t j=1;j<grid.size();++j) {
                Real l=grid[j-1], h=grid[j];
                I excess=mn(k*a/(1-R),k*(d.cap*gc(R*h)/square(R)-square(h)));
                Real minus=f.inverse(hi(excess.h-f.prefix(l)));
                Real plus=f.inverse(h*.5);
                I e=mn(minus,frac(2,3));
                I cap=mx(plus,e*root(1-e));
                val=val+square(cap+h*root(h))/(2-R*h)*((I(h)-l)/(I(h)*l));
                cumulative[j]=max(cumulative[j],val.h);
            }
        }
        for (auto &value:cumulative) value=(.5*R*root(value)).h;
    }
    Real bound(I r,I R) const {
        Real t=min(1.,(r/R).h);
        auto it=std::lower_bound(grid.begin(),grid.end(),t);
        check(it!=grid.end(),"tail length");
        return cumulative[it-grid.begin()];
    }
};

// Contact with the interval of interior pressures. Everything here is
// dimensionless in t=|p0-c|/p0 and V=O/p0. The desired bound is t<=A*V.
struct Leaf {
    I delta,r,R;
    Layout d;
    Real jm,gm,m,T,defect;
    I gamma,j,Gu;
    Leaf(I de,I width,I sup,const Interior& U,Real tail)
        :delta(de),r(width),R(sup),d(layout(delta,r)),
         jm(U.Jmax),gm(U.gmax),m(mul(M0.h,d.Dhi)),T(tail) {
        j=1-.5*r;
        gamma=I(d.alo,d.ahi)*(2-R);

        // g(r)/r is increasing. This also avoids loss for narrow tails.
        Gu=I((gc(r.l)/r.l*j.l).l,min(1.,(gc(r.h)/r.h*j.h).h));
        defect=(root(R*r*.5)/(2-r)).h;
    }
    Real wmax(Real p) const {
        I C=I(m)*p-.25, z=I(p)*delta+r*.5;
        I disc=1-4*C*z;
        if (disc.l<=0 || (2*C*r).h>=1) return R.h;
        return min(R.h,(2*z/(1+root(disc))).h);
    }
    Real wfactor(Real p) const {
        return (I(wmax(p))/(r*(2-r))).h;
    }
    Real p_floor() const {
        return max(lo(1/d.cap),(r/((2-r)*(delta+m*square(r)))).l);
    }
    Real p_ceiling() const {
        return min((ath_tail(r)/d.alo).h,((1-r)/(d.alo*r*(2-r))).h);
    }
    Real lowcase(I p,const Reference& ref) const {
        if (r.h<ref.r.l || p.l>ref.c.h) return 0;
        I q=delta*p*j/r, b=gamma*p;
        Real tlo=pos((I(ref.c.l)/p.h-1).l);
        Real thi=(I(ref.c.h)/p.l-1).h;
        thi=min(thi,(lg(I(r.h)/ref.r.l)/b.l).h);
        if (thi<=0 || thi<tlo) return 0;
        Real lower=pos((Gu-m*p*j*r-q).l);
        Real at_t=(q*(I(tlo)+(1+I(tlo))*expm(I(b.l)*tlo))).l;
        Real gap=max(lower,at_t);
        I U=Gu-q;
        if (gap>U.h || gap>=1) return 0;
        Real t=tlo;
        if (lower>0)
            t=max(t,(lg(1+I(lower)/q.l)/(1+I(b.l))).l);
        I rate=q.l*(1+I(b.l)*(1+I(t))*(1+.5*I(b.l)*t));
        Real ratio=hi(1/rate.l);
        if (lower>0) ratio=min(ratio,hi(thi/lower));
        I norm=mn(root(R/(r*(2-r)))*(1-I(gap)),root(wfactor(2*p.h)));
        return mul(norm.h,ratio);
    }
};

struct Descent {
    Real q0,q1,L;
};
struct Bellman {
    vector<Descent> arcs;
    Real top;
    Bellman(const Leaf& a,Real p,int n) {
        // A dyadic upper cutoff gives a convex majorant up to the
        // cutoff and a constant majorant beyond it.
        I g=(I(a.d.cap)*p-1).positive();
        Real end=std::ceil((g/(1+g)).h*0x1p32)*0x1p-32;
        check(end>0 && end<1 && n<=2048,"Bellman cutoff");
        Real step=end/n;
        check(step*n==end && (n&(n-1))==0,"Bellman steps");
        auto ordinate=[](Real x){return divup(x,1-x);};
        check(end>=(g/(1+g)).h,"cutoff scale");
        top=ordinate(end);
        for (int j=n;j>0;--j) {
            Real x=step*(j-1),y=step*j;
            Real cap=a.wfactor(mul(p,1-x));
            arcs.push_back({ordinate(x),ordinate(y),(square(step)/cap).l});
        }
    }
    Real value(Real lambda) const {
        Real h=top;
        for (auto s:arcs) {
            // Actual choices of nodal heights, one arc at a time.
            // The h on the right is a number, not an enclosure.
            Real L=lo(s.L*lambda);
            Real b=pos(lo(h-s.q1)),a=pos(lo(h-s.q0));
            Real d1=pos(lo(2*std::sqrt(pos(lo(L*b)))));
            Real d2=pos(lo((2*a)/hi(1+srt(hi(1+hi(a/L))))));
            check(h>=s.q1 && s.q1>=s.q0,"Bellman arc");
            Real x=max(s.q0,h-(1-0x1p-21)*min(d1,d2));
            if (x<h) {
                // Check both endpoint inequalities directly. If rounding
                // consumed the slack, the constant segment always works.
                Real m=min(b,lo(x-s.q0));
                if (m>0 && sq(hi(h-x))<=lo((4*L)*m)) h=x;
            }
        }
        return h;
    }
};

struct HighTest {
    Real q,b,factor,gap,top,base,limit,A;
    bool easy=false;
    HighTest(const Leaf& x,I p,const Reference& ref,Real alpha):A(alpha) {
        if (x.r.l>ref.r.h || p.h<ref.c.l) { easy=true; return; }
        I z=x.delta*p*x.j/x.r, beta=x.gamma*p;
        q=z.l; b=beta.l;
        gap=pos((z-x.Gu).l);
        top=min((1-I(ref.c.l)/p.h).h,(lg(I(ref.r.h)/x.r.l)/b).h);
        base=pos((1-I(ref.c.h)/p.l).l);
        limit=(z-x.Gu+x.m*p*x.j*x.r).h;
        if (top<=0 || base>top || limit<=0 || lower(base)>limit) {
            easy=true; return;
        }
        // Concave lower bound of the cost at a positive gap.
        if (lower(top)>limit) {
            Real l=base,h=top;
            for (int j=0;j<10;++j) {
                Real m=(l+h)*.5;
                if (lower(m)>limit) h=m;
                else l=m;
            }
            top=h;
        }
        if (A<=0) return;
        factor=divup(srt(x.wfactor(p.h)),A);
        I c=4*I(x.d.cap)*p.h*square(factor);
        auto hardy=[&](Real t) {
            if ((q*(1+I(b))/(1+I(b)*t)).l>(I(factor)+c*t).h) return true;
            return lower(t)>((I(factor)+c*t)*t).h;
        };
        if (hardy(top)) { easy=true; return; }
        Real l=0,h=top;
        // A strict test at l covers (0,l] since each lower bound on
        // the cost divided by t is nonincreasing there.
        for (int j=0;j<14;++j) {
            Real t=(l+h)*.5;
            if (hardy(t)) l=t;
            else h=t;
        }
        base=max(base,l);
    }
    Real lower(Real t) const {
        I e=expm(-I(b)*t);
        return max(gap,(q*(I(t)-(1-I(t))*e)).l);
    }
    bool prove(const Leaf& x,Real p,int n,Real factor_lambda) const {
        if (easy) return true;
        if (A<=0 || base<=0) return false;
        Bellman B(x,p,n);
        Real end=top;
        // A concave function minus the quadratic upper cost is concave.
        // A constant lower gap can also be used separately.
        Real Z=x.wfactor(p);
        for (Real l=.125;l<0x1p26;l*=factor_lambda) {
            Real lambda=l*Z;
            Real h=B.value(lambda);
            auto right=[&](Real t){ return (I(h)+lambda*square(I(t)/A)).h; };
            if (right(end)<gap) return true;
            auto valid=[&](Real t) {
                I v=expm(-I(b)*t);
                return (q*(I(t)-(1-I(t))*v)).l>right(t);
            };
            if (!valid(end)) continue;
            if (valid(base)) return true;
            Real a=base,u=end;
            for (int j=0;j<11;++j) {
                Real y=(a+u)*.5;
                if (valid(y)) u=y;
                else a=y;
            }
            end=u;
        }
        return false;
    }
};

// Combining the four terms. The rank bound for the part with a minus
// evaluation includes the one-sided Green bound N.
struct Matrix {
    const Leaf& x;
    const Interior& h;
    const Reference& ref;
    Real left[3],tail,room;
    Real W(Real p) const {
        return min(x.R.l,(-2*expm(-.5*x.delta*p)).l);
    }
    Real first(Real p) const {
        return h.initial(lo(p*x.d.Dlo),W(p));
    }
    Matrix(const Leaf& y,const Interior& g,const Reference& u)
        :x(y),h(g),ref(u) {
        Real b=mul(x.gm,x.jm),a=add(b,min(b,h.Nmax));
        auto low=[&](Real p){return (a*(x.r-.5*W(p))).h;};
        I d=square((x.R-x.r).positive());
        Real high=max((.5*a*x.r).h,((.5*a*square(x.r)+b*d)/x.R).h);
        left[0]=max(low(min(ref.c.l,x.p_floor())),high);
        left[1]=low(x.p_floor());
        left[2]=high;
        tail=mul(x.T,x.jm);
        room=lo(1-x.defect);
    }
    Real diagonal(int mode,Real p) const {
        Real g=lo(p*x.d.Dlo);
        return add(h.get(mode==2?h.upper:h.lower,g),pos(left[mode]));
    }
    Real first_mixed(int mode,Real p) const {
        if (mode!=2) return first(p);
        Real sum=0;
        for (int i=0;i<4;++i)
            sum=add(sum,first((((4-i)*I(ref.c.l)+i*I(p))*.25).l)*.25);
        return sum;
    }
    Real total(int mode,Real p,Real alpha) const {
        I mix=I(tail)+alpha*I(first_mixed(mode,p));
        return (I(diagonal(mode,p))+square(mix)/room).h;
    }
    Real allowance(Real p,Real bound) const {
        Real margin=lo(bound-diagonal(2,p));
        if (margin<=0) return 0;
        return pos(((root(I(margin)*room)-tail)/first_mixed(2,p)).l);
    }
};
struct Setting {
    int nt=96,nl=32,nx=200,ng=448,B=2048,cap=192,divisions=6,nq=512;
    int desc=64;
    Real gstep=1.025,tstep=1.025,lambda=1.35;
};
struct Library {
    using Key=array<Real,3>;
    Setting params;
    vector<Tile> tiles;
    vector<MeshPoint> knots;
    Product b;
    std::map<Key,std::unique_ptr<Interior>> cache;
    explicit Library(Setting s):params(s),tiles(variation(s.nt)),
        knots(mesh_list(s.nl,20)),b(2048) {}
    const Interior& obtain(I delta,I r) {
        I xi=ath_tail(r);
        Real step=xi.h<=3?.0625:xi.h<=5?.125:xi.h<=9?.25:.5;
        Real X=std::ceil(xi.h/step)*step;
        Real X0=max(0.,X-2*step);
        check(X>=xi.h && X0<=xi.l,"Green library");
        Real l=max(0.,std::floor(8*delta.l)/8),u=min(1.68,std::ceil(8*delta.h)/8);
        if (delta.h<=.125) {
            l=0; u=delta.h<=.015625?.015625:.125;
        }
        check(l<=delta.l && u>=delta.h,"mass group");
        Key key{X,l,u};
        I z0=2/(1+ex(2*I(X0))),z1=2/(1+ex(2*I(X)));
        I yr(z1.l,min(z0.h,tailmax(u,mass_offset(u)).h));
        check(yr.l<=r.l && yr.h>=r.h,"group coverage");
        auto it=cache.find(key);
        if (it!=cache.end()) return *it->second;
        Layout d=layout(I(l,u),yr);
        Green gr(X,params.B,params.nx,params.ng);
        Geometry geo(tiles,d,&gr);
        auto item=std::make_unique<Interior>(geo,gr,knots,d,params.gstep);
        return *cache.emplace(key,std::move(item)).first->second;
    }
};
Real minimum_tail(I delta,Real C) {
    Real a=(delta.l/(I(C)+delta.h*.5)).l,b=min(1.,2*delta.h/C);
    for (int j=0;j<18;++j) {
        Real t=.5*(a+b);
        if ((C*gc(t)-square(t)).h<delta.l) a=t;
        else b=t;
    }
    return a;
}

struct Counts {
    long long slabs=0,boxes=0,low=0,high=0,curves=0,failures=0;
    Real worst[2]{};
    int shown=0;
    void record(const Matrix& m,int kind,I p,Real alpha,Real test) {
        if (kind<2) worst[kind]=max(worst[kind],test);
        if (!(test>=0 && test<=.96875)) {
            ++failures;
            if (++shown<=8)
            std::fprintf(stderr,"fail type %d test %.7g delta %.7g r %.7g p %.7g alpha %.7g D %.5g T %.5g \n",
                        kind,test,m.x.delta.l,m.x.r.l,p.l,alpha,m.diagonal(kind,p.l),m.tail);
        }
    }
    void slab(I delta,Library& lib,Real width,Real pressure_step) {
        auto s=lib.params;
        I R=tailmax(delta,mass_offset(delta));
        Real lower=minimum_tail(delta,ceiling(delta).h);
        Layout d=layout(delta,I(lower,R.h));
        Reference ref(lib.b,delta,d,R,s.cap);
        Extent T(lib.b,delta,d,R,s.divisions,s.nq,s.tstep);
        ++slabs;
        check(lower>0 && lower<R.h,"coverage");
        for (Real r=lower;r<R.h;) {
            Real step=r>.65?1+(width-1)*.5:width;
            I v(r,min(R.h,r*step));
            auto& g=lib.obtain(delta,v);
            Leaf x(delta,v,R,g,T.bound(v,R));
            Matrix M(x,g,ref);
            ++boxes;
            check(v.h>r && M.room>0 && ref.r.l>0,"spatial partition");
            record(M,0,ref.c,0,M.total(0,ref.c.l,0));
            Real p=x.p_floor(),top=ref.c.h;
            if (p<=top && v.h>=ref.r.l) do {
                I z(p,min(top,p*pressure_step));
                ++low;
                Real alpha=x.lowcase(z,ref);
                if (alpha>0) record(M,1,z,alpha,M.total(1,p,alpha));
                p=z.h;
            } while (p<top);
            p=ref.c.l; top=x.p_ceiling();
            if (p<=top && v.l<=ref.r.h) do {
                I z(p,min(top,p*pressure_step));
                ++high;
                Real A=M.allowance(p,.96875);
                HighTest test(x,z,ref,A);
                if (!test.easy) ++curves;
                if (!test.prove(x,z.h,s.desc,s.lambda)) record(M,2,z,A,1);
                p=z.h;
            } while (p<top);
            r=v.h;
        }
    }
    void report(int k) const {
        std::printf("%d %lld %lld %lld %lld %lld %lld %.8f %.8f\n",
                    k,slabs,boxes,low,high,curves,failures,worst[0],worst[1]);
        std::fflush(stdout);
    }
};

void run() {
    Setting s;
    Library lib(s);
    halfline(s.nt,s.nl);
    Real edge[]={0x1p-47,0x1p-29,0x1p-17,0x1p-10,0x1p-6,.125,.5,1,frac(5,3).h};
    long long errors=0;
    for (int i=0;i<8;++i) {
        Counts c;
        Real delta=i<2?1.24:i==2?1.12:i==3?1.06:1.025;
        Real space=i<2?1.16:i==2?1.12:i==3?1.055:1.025;
        Real press=i<2?1.19:i==2?1.12:i==3?1.08:1.035;
        for (Real a=edge[i];a<edge[i+1];) {
            I cell(a,min(edge[i+1],a*delta));
            check(cell.h>a,"mass partition");
            c.slab(cell,lib,space,press);
            a=cell.h;
        }
        c.report(i);
        errors+=c.failures;
    }
    std::printf("library %zu\n",lib.cache.size());
    check(!errors,"cover");
}
}
int main() {
    check(std::fegetround()==FE_TONEAREST,"rounding mode");
    run();
}
