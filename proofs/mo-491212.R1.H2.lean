import OMAReductions.R_mo_491212_R1
-- Credit: @longvvy
namespace OMA.P_mo_491212_R1_H2
open Filter Topology Finset OMA.S_mo_491212 OMA.R_mo_491212_R1
open scoped BigOperators
abbrev l (n:ℕ):=Finset (Fin n)
abbrev q0 (n:ℕ):=Finset (Fin n×Fin n)
abbrev q1 (n:ℕ):=(Finset.univ:Finset (Rel n))
abbrev q2 (n:ℕ):=(Finset.univ:Finset (Fin n))
abbrev q3:=(Finset.univ:Finset (Fin 4))
abbrev q4 {n:ℕ} (P:Rel n):=IsPartialOrder P
abbrev q5:=normalizer
abbrev O {α} (s:Finset α):=s.powerset
lemma J {α} {s:Finset α} {p:α->Prop} [DecidablePred p] {x} (h:x∈s.filter p):x∈s/\p x:=Finset.mem_filter.mp h
lemma Q {α} {s:Finset α} {p:α->Prop} [DecidablePred p] {x} (h:x∈s/\p x):x∈s.filter p:=Finset.mem_filter.mpr h
lemma q6 {α β} {s:Finset α} {t:Finset β} {x} (h:x∈s×ˢt):x.1∈s/\x.2∈t:=Finset.mem_product.mp h
lemma q7 {α β} {s:Finset α} {t:Finset β} {x} (h:x.1∈s/\x.2∈t):x∈s×ˢt:=Finset.mem_product.mpr h
lemma q8 {α} {s t:Finset α} (h:t∈s.powerset):t⊆s:=Finset.mem_powerset.mp h
lemma q9 {α} {s t:Finset α} (h:t⊆s):t∈s.powerset:=Finset.mem_powerset.mpr h
lemma qa {α} [DecidableEq α] {s t:Finset α} {x} (h:x∈s\t):x∈s/\x∉t:=Finset.mem_sdiff.mp h
lemma qb {α} [DecidableEq α] {s t:Finset α} {x} (h:x∈s/\x∉t):x∈s\t:=Finset.mem_sdiff.mpr h
lemma qc {α} [DecidableEq α] {s t:Finset α} {x} (h:x∈s∪t):x∈s\/x∈t:=Finset.mem_union.mp h
lemma qe {α} [DecidableEq α] {s:Finset α} (t:Finset α) {x} (h:x∈s):x∈s∪t:=Finset.mem_union_left t h
lemma qf {α} [DecidableEq α] (s:Finset α) {t:Finset α} {x} (h:x∈t):x∈s∪t:=Finset.mem_union_right s h
lemma qg {α β} [DecidableEq β] {s:Finset α} {f:α->Finset β} {b} (h:b∈s.biUnion f):∃ a∈s,b∈f a:=Finset.mem_biUnion.mp h
lemma qh {α β} [DecidableEq β] {s:Finset α} {f:α->Finset β} {b} (h:∃ a∈s,b∈f a):b∈s.biUnion f:=Finset.mem_biUnion.mpr h
lemma qi {α β} [DecidableEq β] {s:Finset α} {f:α->β} {b} (h:b∈s.image f):∃ a∈s,f a=b:=Finset.mem_image.mp h
lemma qj {α β} [DecidableEq β] {s:Finset α} {f:α->β} {b} (h:∃ a∈s,f a=b):b∈s.image f:=Finset.mem_image.mpr h
abbrev qk:=@Finset.card_le_card
abbrev qm:=@Finset.sum_le_sum
lemma qn {α β} (s:Finset α) (t:Finset β):#(s×ˢt)=#s*#t:=Finset.card_product s t
lemma qo {α} (s:Finset α):#(s.powerset)=2^#s:=Finset.card_powerset s
abbrev qp:=@Finset.sum_const
abbrev qq:=@Finset.card_biUnion_le
abbrev qr:=@Finset.card_union_le
abbrev qs:=@Finset.card_union_of_disjoint
abbrev qu:=@Finset.card_sdiff_of_subset
abbrev qv:=@Finset.disjoint_left
lemma qw {α} [Fintype α] (x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
abbrev qx:=@Finset.mem_compl
abbrev qy:=@Finset.card_le_card_of_injOn
abbrev qz:=@Finset.sum_fiberwise_of_maps_to
abbrev w0:=@Finset.notMem_empty
abbrev w1:=@Finset.empty_subset
abbrev w2:=@Finset.subset_univ
abbrev w3:=@Finset.sdiff_subset
lemma w4 {α} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b<->a≠b/\a∈s:=Finset.mem_erase
lemma w5 {α} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s<->a=b\/a∈s:=Finset.mem_insert
lemma w6 {α} {a b:α}:a∈({b}:Finset α)<->a=b:=Finset.mem_singleton
lemma w7 {n m:ℕ}:m∈Finset.range n<->m<n:=Finset.mem_range
lemma w8 {α} {n:ℕ} {s t:Finset α}:t∈s.powersetCard n<->t⊆s/\#t=n:=Finset.mem_powersetCard
abbrev w9:=@Finset.card_image_of_injOn
lemma wa {α} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p<->a∈s/\p a:=Finset.mem_filter
lemma wb {α β} {s:Finset α} {t:Finset β} {p:α×β}:p∈s×ˢt<->p.1∈s/\p.2∈t:=Finset.mem_product
lemma wc {α} {s t:Finset α}:t∈s.powerset<->t⊆s:=Finset.mem_powerset
lemma wd {α} [DecidableEq α] {s t:Finset α} {a:α}:a∈s\t<->a∈s/\a∉t:=Finset.mem_sdiff
lemma wf {α} [DecidableEq α] {s t:Finset α} {a:α}:a∈s∪t<->a∈s\/a∈t:=Finset.mem_union
lemma wh {α β} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f<->∃ a∈s,f a=b:=Finset.mem_image
abbrev wi:=@Finset.sum_mul
abbrev wj:=@Finset.sum_congr
abbrev wk:=@Finset.card_filter_le
abbrev wl:=@Finset.exists_subset_card_eq
abbrev wm:=@Finset.subset_union_left
abbrev wn:=@Finset.subset_union_right
abbrev wo:=@Finset.union_subset
abbrev wp:=@Finset.card_powersetCard
lemma wq {α} [Fintype α]:#(Finset.univ:Finset α)=Fintype.card α:=Finset.card_univ
abbrev wr:=@Finset.card_range
lemma ws {α} [DecidableEq α] {s t:Finset α} {a:α}:a∈s∩t<->a∈s/\a∈t:=Finset.mem_inter
lemma wt (n:ℕ):Fintype.card (Fin n)=n:=Fintype.card_fin n
abbrev wu:=@Fintype.piFinset
abbrev wv:=@Fintype.mem_piFinset
abbrev ww:=@Fintype.card_piFinset
abbrev wx:=@Nat.mul_le_mul_right
abbrev wy:=@Nat.mul_le_mul_left
abbrev wz:=@Nat.mul_le_mul
abbrev y0:=@Nat.pow_le_pow_right
abbrev y1:=@Nat.pow_le_pow_left
abbrev y2:=@Nat.div_mul_le_self
abbrev y3:=@Nat.le_of_mul_le_mul_right
abbrev y4:=@Nat.le_succ
abbrev y5:=@Bool.false_ne_true
abbrev y6:=@Bool.eq_false_iff
abbrev y7:=@smul_eq_mul
lemma y8 {k a b:ℕ} [NeZero k] (h:a<=b):k^a<=k^b:=Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne k)) h
lemma y9 {α} {s:Finset α} {p:α->Prop} [DecidablePred p]:s.filter p⊆s:=Finset.filter_subset p s
lemma ya {α} [Fintype α] {x:α}:x∈(Finset.univ:Finset α):=Finset.mem_univ x
lemma yb {α} [DecidableEq α] {s t:Finset α} {x:α} (h:x∈s):x∈s∪t:=Finset.mem_union_left t h
lemma yc {α} [DecidableEq α] {s t:Finset α} {x:α} (h:x∈t):x∈s∪t:=Finset.mem_union_right s h
lemma yd {a b c:ℕ} (h:a<=b):a*c<=b*c:=Nat.mul_le_mul_right c h
lemma ye {a b c:ℕ} (h:a<=b):c*a<=c*b:=Nat.mul_le_mul_left c h
lemma yf {M} [Monoid M] (a:M) (m n:ℕ):a^(m+n)=a^m*a^n:=pow_add a m n
lemma yg {M} [Monoid M] (a:M) (m n:ℕ):a^(m*n)=(a^m)^n:=pow_mul a m n
abbrev yh:=@Or.inl
abbrev yi:=@Or.inr
abbrev yj:=@absurd
abbrev yk:=@congrArg
abbrev yl:=@congrFun
abbrev ym:=@le_trans
abbrev yn:=@lt_of_not_ge
abbrev yo:=@Finset.univ
abbrev yp:=@Finset.range
abbrev yr:=@Finset.mul_sum
abbrev ys:=@Finset.sum_add_distrib
abbrev yt:=@Finset.card_filter
abbrev yu:=@Finset.not_subset
abbrev yw:=@Finset.ext_iff
abbrev yx:=@Prod.mk.injEq
abbrev yy:=@Fin.ext_iff
abbrev yz:=@Nat.sub_le
abbrev z0:=@Nat.add_le_add
abbrev z1:=@Nat.lt_succ_of_le
abbrev z2:=@Nat.lt_succ_iff
abbrev z3:=@mul_comm
abbrev z4:=@mul_assoc
abbrev z5:=@true_and
abbrev z6:=@Bool.eq_iff_iff
abbrev z8:=@Finset.inter_subset_left
abbrev z9:=@Finset.inter_subset_right
abbrev za:=@Nat.add_le_add_left
abbrev zb:=@Nat.div_le_div_right
abbrev zc:=@Nat.div_le_self
abbrev zd:=@Finset.card_insert_of_notMem
abbrev ze:=@Finset.mem_image_of_mem
abbrev zf:=@Finset.eq_empty_iff_forall_notMem
abbrev zg:=@Classical.choose_spec
abbrev zh:=@Nat.sqrt
abbrev zj:=@Bool.eq_true_of_not_eq_false
abbrev zk:=@Nat.le_div_iff_mul_le
abbrev zl:=@Fintype.card_coe
abbrev zm:=@Nat.lt_div_mul_add
abbrev zn:=@Nat.le_mul_of_pos_right
abbrev zo:=@Nat.zero_le
abbrev zp:=@Finset.disjoint_right
abbrev zq:=@Nat.descFactorial_eq_factorial_mul_choose
abbrev zr:=@Real.sqrt_eq_rpow
abbrev zs:=@Real.rpow_le_rpow_of_exponent_le
lemma zt {n:ℕ} (X:Finset (Fin n)):X.card<=n:=(Finset.card_le_univ X).trans_eq (Finset.card_fin n)
lemma zu {n:ℕ} (E:Finset (Fin n×Fin n)):E.card<=n^2:=by rw[sq];exact (Finset.card_le_univ E).trans_eq (by rw[Fintype.card_prod,Fintype.card_fin])
lemma zv {a b c:ℕ} [NeZero b]:a<=c/b<->a*b<=c:=Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne b))
lemma zx {a b:ℕ} [NeZero b]:a<a/b*b+b:=Nat.lt_div_mul_add (Nat.pos_of_ne_zero (NeZero.ne b))
abbrev zy:=@le_of_mul_le_mul_right
abbrev zz:=@Finset.card_erase_lt_of_mem
abbrev j0:=@Finset.card_eq_sum_ones
abbrev j1:=@Finset.card_erase_add_one
abbrev j2:=@Finset.mem_insert_of_mem
abbrev j3:=@Finset.mem_singleton_self
abbrev j4:=@Finset.sum_le_sum_of_subset_of_nonneg
abbrev j5:=@Finset.card_sdiff_add_card_eq_card
abbrev j6:=@Finset.mem_insert_self
abbrev j7:=@Finset.card_image_le
abbrev j8:=@Finset.Subset.refl
abbrev j9:=@Bool.false_eq_true
abbrev ja:=@Nat.sub_add_cancel
abbrev jb:=@Nat.descFactorial_le_pow
abbrev jc:=@eventually_ge_atTop
abbrev jd:=@Real.rpow_add
abbrev je:=@Finset.exists_max_image
abbrev jf:=@mul_le_mul_of_nonneg_left
abbrev jg:=@Finset.disjoint_union_left
abbrev jh:=@Finset.disjoint_union_right
abbrev ji:=@Finset.sdiff_subset_sdiff
abbrev jj:=@Finset.le_card_sdiff
abbrev jk:=@Finset.union_sdiff_cancel_right
abbrev jl:=@Finset.card_compl
abbrev jm:=@Finset.card_add_card_compl
abbrev jn:=@Fintype.card_fun
abbrev jo:=@Fintype.card_bool
abbrev jp:=@Nat.le_self_pow
abbrev jq:=@Nat.factorial_pos
abbrev jr:=@Real.log_pow
abbrev js:=@Real.rpow_mul
abbrev jt:=@Real.rpow_le_rpow
abbrev ju:=@Real.log_le_log
abbrev jv:=@Finset.subset_insert
abbrev jw:=@Finset.sdiff_union_inter
abbrev jx:=@Finset.sum_empty
abbrev jy:=@Finset.card_eq_zero
abbrev jz:=@Nat.div_le_div_left
abbrev k1:=@Finset.card_pos
abbrev k2:=@Finset.sdiff_empty
abbrev k3:=@Finset.inter_eq_left
abbrev k4:=@disjoint_compl_left
abbrev k5:=@disjoint_compl_right
abbrev k6:=@Nat.one_le_pow
abbrev k7:=@Nat.succ_le_succ
abbrev k8:=@Nat.mul_pos
abbrev k9:=@Nat.div_pos
abbrev ka:=@le_of_mul_le_mul_left
abbrev kb:=@mul_le_mul
abbrev kd:=@Real.log_nonneg
abbrev ke:=@Real.one_le_rpow
abbrev kf:=@Real.rpow_pos_of_pos
abbrev kg:=@Real.div_rpow
abbrev kh:=@div_le_div_of_nonneg_left
abbrev ki:=@div_le_div_iff₀
abbrev kj:=@div_le_iff₀
abbrev kk:=@div_lt_iff₀
abbrev kl:=@sub_le_iff_le_add
abbrev km:=@mul_right_comm
abbrev kn:=@sq_nonneg
abbrev ko:=@and_congr_right
abbrev kp:=@le_max_left
abbrev kq:=@le_max_right
abbrev kr:=@not_false_eq_true
abbrev ks:=@decide_eq_true_eq
abbrev kt:=@and_assoc
abbrev ku:=@not_or
lemma kv (n:ℕ):0 < q5 n:=by{
unfold q5;have d:0∈yp (n+1):=w7.mpr (Nat.succ_pos n);have e:0 < n.choose 0*2^(n-0)*2^(0*(n-0)):=by simp
exact lt_of_lt_of_le e (single_le_sum
 (f:=λb=>n.choose b*2^(n-b)*2^(b*(n-b)))
 (λ_ _=>zo _) d)}
lemma kw (n:ℕ): 2^(n^2+6*n)<=((n+1)*q5 n)^4:=by{
let b:=n/2;have g:b∈yp (n+1):=w7.mpr (by omega);have i:n.choose b*2^(n-b)*2^(b*(n-b))<=q5 n:=single_le_sum (f:=λj=>n.choose j*2^(n-j)*2^(j*(n-j)))
 (λ_ _=>zo _) g
have e:2^n<=(n+1)*n.choose b:=by
 rw[←Nat.sum_range_choose n]
 calc ∑j∈yp (n+1),n.choose j<=∑_j∈yp (n+1),n.choose b:=qm λj _=>Nat.choose_le_middle j n
  _=(n+1)*n.choose b:=by rw[qp,wr,y7]
have k:2^(n+(n-b)+b*(n-b))<=(n+1)*q5 n:=by
 calc 2^(n+(n-b)+b*(n-b))=2^n*2^(n-b)*2^(b*(n-b)):=by rw[yf,yf]
  _<=((n+1)*n.choose b)*2^(n-b)*2^(b*(n-b)):=yd (yd e)
  _=(n+1)*(n.choose b*2^(n-b)*2^(b*(n-b))):=by ring
  _<=(n+1)*q5 n:=ye i
have m:n^2+6*n<=4*(n+(n-b)+b*(n-b)):=by
 have o:n % 2=0\/n % 2=1:=by omega
 rcases o with r|t
 . have q:n=2*b:=by omega
   have d:n-b=b:=by omega
   rw[d,q];nlinarith only
 . have q:n=2*b+1:=by omega
   have d:n-b=b+1:=by omega
   rw[d,q];nlinarith only
calc 2^(n^2+6*n)<=2^(4*(n+(n-b)+b*(n-b))):=y8 m
 _=(2^(n+(n-b)+b*(n-b)))^4:=by rw[z3,yg]
 _<=((n+1)*q5 n)^4:=y1 k 4}
lemma kx (n:ℕ): 2^(n^2/4)<=q5 n:=by{
let b:=n/2;have e:b∈yp (n+1):=w7.mpr (by omega);have g:n.choose b*2^(n-b)*2^(b*(n-b))<=q5 n:=single_le_sum (f:=λj=>n.choose j*2^(n-j)*2^(j*(n-j)))
 (λ_ _=>zo _) e
have m:1<=n.choose b*2^(n-b):=by have o:0 < n.choose b:=Nat.choose_pos (by omega);exact k8 o (pow_pos (by decide) _)
have q:n^2/4=b*(n-b):=by
 have i:n % 2=0\/n % 2=1:=by omega
 rcases i with r|m
 . have k:n=2*b:=by omega
   have d:n-b=b:=by omega
   rw[d,k];have : (2*b)^2=4*(b*b):=by ring
   omega
 . have k:n=2*b+1:=by omega
   have d:n-b=b+1:=by omega
   rw[d,k];have : (2*b+1)^2=4*(b*(b+1))+1:=by ring
   omega
calc 2^(n^2/4)=1*2^(b*(n-b)):=by rw[q,one_mul]
 _<=(n.choose b*2^(n-b))*2^(b*(n-b)):=yd m
 _<=q5 n:=g}
lemma ky (m r a b:ℕ) (_hb:0 < b) (e:b<=a) (_hr:0 < r): (∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k)*(a^(m-m/r)*b^(m/r))<=(a+b)^m:=by{
rw[wi];have f:∀k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k*(a^(m-m/r)*b^(m/r))<=m.choose k*(a^(m-k)*b^k):=by
 intro k i;have j:k<=m/r:=(J i).2;have o:m/r<=m:=zc m r;have g:m-k=(m-m/r)+(m/r-k):=by omega
 have d:m/r=k+(m/r-k):=by omega
 apply wy
 calc a^(m-m/r)*b^(m/r)=a^(m-m/r)*(b^k*b^(m/r-k)):=by rw[←yf,←d]
  _=(a^(m-m/r)*b^(m/r-k))*b^k:=by ring
  _<=(a^(m-m/r)*a^(m/r-k))*b^k:=yd (ye (y1 e _))
  _=a^(m-k)*b^k:=by rw[←yf,←g]
calc ∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k*(a^(m-m/r)*b^(m/r))<=∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k*(a^(m-k)*b^k):=qm f
 _<=∑k∈yp (m+1),m.choose k*(a^(m-k)*b^k):=j4 (y9) (λ_ _ _=>zo _)
 _=(b+a)^m:=by rw[add_pow];apply wj rfl;intro k _;simp only[Nat.cast_id];ring
 _=(a+b)^m:=by rw[Nat.add_comm]}
lemma kz (m:ℕ): (∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^4*27^m <=16^m*(2^m)^4:=by{
have h:=ky m 4 3 1 (by decide) (by decide) (by decide);simp only[one_pow,mul_one] at h;have d:=y1 h 4;rw[mul_pow,←yg,←yg] at d;have e:3*m<=(m-m/4)*4:=by omega
have f:27^m<=3^((m-m/4)*4):=by
 calc 27^m=(3^3)^m:=by norm_num
  _=3^(3*m):=by rw[←yg]
  _<=3^((m-m/4)*4):=y0 (by decide) e
have g:(3+1)^(m*4)=16^m*(2^m)^4:=by
 calc (3+1)^(m*4)=4^(4*m):=by rw[z3]
  _=(4^4)^m:=by rw[yg]
  _=(16*2^4)^m:=by norm_num
  _=16^m*(2^4)^m:=mul_pow _ _ _
  _=16^m*(2^m)^4:=by rw[←yg,←yg,z3 4 m]
calc (∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^4*27^m<=(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^4 *3^((m-m/4)*4):=ye f
 _<=(3+1)^(m*4):=d
 _=16^m*(2^m)^4:=g}
lemma d0 (m:ℕ): (∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)^4*27^m <=16^m*(2^m)^4:=by{
have e:∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k <=∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k:=by
 have f:∀k∈(yp (m+1)).filter (λk=>m-m/4<=k),m-k∈(yp (m+1)).filter (λk=>k<=m/4):=by intro k d;simp only[wa,w7] at d ⊢;omega
 have i:∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k =∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose (m-k):=by apply wj rfl;intro k d;have o:k<=m:=z2.mp (w7.mp (J d).1);exact (Nat.choose_symm o).symm
 rw[i];have g:∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose (m-k)=∑j∈((yp (m+1)).filter (λk=>m-m/4<=k)).image (λk=>m-k),m.choose j:=by rw[sum_image];intro a r b t q;dsimp only at q;have v:a<=m:=z2.mp (w7.mp (J r).1);have w:b<=m:=z2.mp (w7.mp (J t).1);omega
 rw[g];apply j4
 . intro j u;obtain⟨k,d,rfl⟩:=qi u;exact f k d
 . intro _ _ _;exact zo _
exact (yd (y1 e 4)).trans (kz m)}
lemma d1 {n:ℕ} (L:Layering n) (S:q0 n) (q:S⊆optionalPairs L): q4 (relationFromLayers L S):=by{
have i:∀x y,(x,y)∈S->(L x).val+1=(L y).val:=λx y h =>
 (J (q h)).2
have o:∀x y,relationFromLayers L S x y=true->(L x).val<=(L y).val:=by
 intro x y h;simp only[relationFromLayers,ks] at h;rcases h with rfl|⟨g,u⟩|e
 . exact le_rfl
 . omega
 . have:=i x y e;omega
have d:∀x y,relationFromLayers L S x y=true->x≠y->(L x).val < (L y).val:=by
 intro x y h f;simp only[relationFromLayers,ks] at h;rcases h with rfl|⟨g,u⟩|e
 . exact yj rfl f
 . omega
 . have:=i x y e;omega
refine⟨⟨λx=>by simp[relationFromLayers],λx y z e hyz=>?_⟩,λx y e hyx=>?_⟩
. by_cases g:x=y
  . subst g;exact hyz
  . by_cases j:y=z
    . subst j;exact e
    . have r:=d x y e g;have t:=d y z hyz j;have k:(L x).val=0:=by have:=(L z).isLt;omega
      have m:(L z).val=2:=by have:=(L z).isLt;omega
      simp[relationFromLayers,k,m]
. by_contra f;have r:=d x y e f;have t:=d y x hyx (Ne.symm f);omega}
def d2 {n:ℕ} (L:Layering n) (S:q0 n):Prop:=(∀x:Fin n,(L x).val=0->∃y:Fin n,(L y).val=1/\(x,y)∈S)/\(∀y:Fin n,(L y).val=1->(∃x:Fin n,(L x).val=0/\(x,y)∈S)/\(∃z:Fin n,(L z).val=2/\(y,z)∈S))/\(∀z:Fin n,(L z).val=2->∃y:Fin n,(L y).val=1/\(y,z)∈S)
lemma d3 {n:ℕ} {L:Layering n} {S:q0 n} (D:S⊆optionalPairs L) (m:d2 L S) (x:Fin n): ((L x).val=0<->∀y,relationFromLayers L S y x=true->y=x)/\((L x).val=2<->∀y,relationFromLayers L S x y=true->y=x):=by{
have o:∀a b,(a,b)∈S->(L a).val+1=(L b).val:=λa b h =>
 (J (D h)).2
constructor
. constructor
  . intro q y g;simp only[relationFromLayers,ks] at g;rcases g with rfl|⟨_,I⟩|f
    . rfl
    . omega
    . have:=o y x f;omega
  . intro i;have t:(L x).val≠1:=by
     intro j;obtain⟨⟨a,G,u⟩,_⟩:=m.2.1 x j;have d:relationFromLayers L S a x=true:=by simp[relationFromLayers,u]
     have e:=i a d;subst e;omega
    have E:(L x).val≠2:=by
     intro r;obtain⟨y,v,w⟩:=m.2.2 x r;have d:relationFromLayers L S y x=true:=by simp[relationFromLayers,w]
     have e:=i y d;subst e;omega
    have:=(L x).isLt
    omega
. constructor
  . intro r y g;simp only[relationFromLayers,ks] at g;rcases g with rfl|⟨K,_⟩|f
    . rfl
    . omega
    . have:=o x y f;omega
  . intro k;have F:(L x).val≠0:=by
     intro q;obtain⟨y,v,c⟩:=m.1 x q;have d:relationFromLayers L S x y=true:=by simp[relationFromLayers,c]
     have e:=k y d;subst e;omega
    have t:(L x).val≠1:=by
     intro j;obtain⟨_,⟨z,H,p⟩⟩:=m.2.1 x j;have d:relationFromLayers L S x z=true:=by simp[relationFromLayers,p]
     have e:=k z d;subst e;omega
    have:=(L x).isLt
    omega}
lemma d4 {n:ℕ} {d e:Layering n} {f g:q0 n} (i:f⊆optionalPairs d) (j:g⊆optionalPairs e) (m:d2 d f) (o:d2 e g) (q:relationFromLayers d f=relationFromLayers e g): d=e/\f=g:=by{
have w:d=e:=by
 funext x
 apply Fin.ext;have r:=d3 i m x;have t:=d3 j o x;rw[q] at r;have z:(d x).val=0<->(e x).val=0:=r.1.trans t.1.symm;have h2':(d x).val=2<->(e x).val=2:=r.2.trans t.2.symm;have b:=(d x).isLt;have c:=(e x).isLt;omega
subst w;refine⟨rfl,?_⟩;ext ⟨x,y⟩;have k:∀S,S⊆optionalPairs d->((x,y)∈S<->(x,y)∈optionalPairs d/\relationFromLayers d S x y=true):=by
 intro S a;constructor
 . intro h;exact⟨a h,by simp[relationFromLayers,h]⟩
 . rintro⟨hopt,hrel⟩
   have v:(d x).val+1=(d y).val:=(J hopt).2;simp only[relationFromLayers,ks] at hrel;rcases hrel with rfl|⟨z,t⟩|u
   . omega
   . omega
   . exact u
rw[k f i,k g j,q]}
lemma d5 (n:ℕ): ∑L:Layering n,#(O (optionalPairs L))=q5 n:=by{
classical
have m:∀L:Layering n,#(optionalPairs L)=#(yo.filter λx:Fin n=>(L x).val=1)*(n-#(yo.filter λx:Fin n=>(L x).val=1)):=by
 intro L;let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2;have q:optionalPairs L=(A×ˢB)∪(B×ˢC):=by ext ⟨x,y⟩;simp only[optionalPairs,A,B,C,wa,qw,z5,wf,wb];have i:=(L x).isLt;have R:=(L y).isLt;omega
 have v:Disjoint (A×ˢB) (B×ˢC):=by rw[qv];intro⟨x,y⟩ j o;simp only[A,B,C,wb,wa,qw,z5] at j o;omega
 have p:Disjoint A C:=by rw[qv];intro x j o;simp only[A,C,wa,qw,z5] at j o;omega
 have K:#A+#B+#C=n:=by
  have r:A∪B∪C=yo:=by
   ext x;simp only[A,B,C,wf,wa,qw,z5,iff_true]
   have:=(L x).isLt;omega
  have F:Disjoint A B:=by rw[qv];intro x j o;simp only[A,B,wa,qw,z5] at j o;omega
  have G:Disjoint (A∪B) C:=by rw[qv];intro x j o;simp only[A,B,C,wf,wa,qw,z5] at j o;omega
  rw[←qs F,←qs G,r];simp
 rw[q,qs v,qn,qn];have D:n-#B=#A+#C:=by omega
 rw[D];ring
have E:∀L:Layering n,#(O (optionalPairs L))=2^(#(yo.filter λx:Fin n=>(L x).val=1)*(n-#(yo.filter λx:Fin n=>(L x).val=1))):=by intro L;rw[qo,m L]
simp_rw[E];let d (L:Layering n):l n:=yo.filter λx=>(L x).val=1;rw[←qz (g:=d) (t:=yo) (λ_ _=>ya)];have u:∀B:l n,#(yo.filter λL:Layering n=>d L=B)=2^(n-#B):=by
 intro B;let e : {L:Layering n // d L=B} ≃ ({x:Fin n // x∉B}->Bool):=
  { toFun:=λ⟨L,_⟩ x=>decide ((L x.1).val=2)
    invFun:=λf=>⟨λx=>if i:x∈B then 1 else if f ⟨x,i⟩ then 2 else 0,by
     ext x;simp only[d,wa,qw,z5];by_cases i:x∈B
     . simp[i]
     . simp only[i,↓reduceDIte];cases f ⟨x,i⟩<;>simp⟩
    left_inv:=λ⟨L,c⟩=>by
     apply Subtype.ext
     funext x
     apply Fin.ext;by_cases i:x∈B
     . have j:(L x).val=1:=by
        have:=(J (c ▸ i)).2;exact this
       simp[i,j]
     . have M:(L x).val≠1:=by
        intro j;exact i (c ▸ Q ⟨qw x,j⟩)
       have P:=(L x).isLt;simp only[i,↓reduceDIte,ks];split_ifs<;>omega
    right_inv:=λf=>by
     funext ⟨x,i⟩
     simp only[i,↓reduceDIte];cases f ⟨x,i⟩<;>simp }
 have H:#(yo.filter λL:Layering n=>d L=B)=Fintype.card {L:Layering n // d L=B}:=(Fintype.card_subtype _).symm;rw[H,Fintype.card_congr e,jn,jo];have w:Fintype.card {x:Fin n // x∉B}=n-#B:=by rw[Fintype.card_subtype_compl,wt,zl]
 rw[w]
have z:∑B:l n,∑L∈yo.filter (λL:Layering n=>d L=B),2^(#(d L)*(n-#(d L)))=∑B:l n,2^(n-#B)*2^(#B*(n-#B)):=by
 apply wj rfl;intro B _;have k:∑L∈yo.filter (λL:Layering n=>d L=B),2^(#(d L)*(n-#(d L)))=∑_L∈yo.filter (λL:Layering n=>d L=B),2^(#B*(n-#B)):=by apply wj rfl;intro L c;rw[(J c).2]
 rw[k,qp,y7,u B]
rw[z];rw[←qz (g:=Finset.card) (t:=yp (n+1))
 (λB _=>w7.mpr (z1 (by simpa using B.card_le_univ)))]
unfold q5;apply wj rfl;intro b S;have k:∑B∈yo.filter (λB:l n=>#B=b),2^(n-#B)*2^(#B*(n-#B))=∑_B∈yo.filter (λB:l n=>#B=b),2^(n-b)*2^(b*(n-b)):=by apply wj rfl;intro B N;rw[(J N).2]
rw[k,qp,y7];have a:#(yo.filter (λB:l n=>#B=b))=n.choose b:=by
 have I:(yo.filter (λB:l n=>#B=b))=(q2 n).powersetCard b:=by ext B;simp[mem_powersetCard]
 rw[I,wp,wq,wt]
rw[a,z4]}
lemma d6 {n:ℕ} (L:Layering n) [DecidablePred λS=>¬d2 L S] :
 let a:=#(yo.filter λx:Fin n=>(L x).val=0)
 let b:=#(yo.filter λx:Fin n=>(L x).val=1)
 let c:=#(yo.filter λx:Fin n=>(L x).val=2);
 #((O (optionalPairs L)).filter λS=>¬d2 L S)*2^min (min a b) c <=(a+2*b+c)*2^(b*(a+c)):=by{
classical
intro a b c;let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2;have o:optionalPairs L=(A×ˢB)∪(B×ˢC):=by ext ⟨x,y⟩;simp only[optionalPairs,A,B,C,wa,qw,z5,wf,wb];have K:=(L x).isLt;have w:=(L y).isLt;omega
have U:Disjoint (A×ˢB) (B×ˢC):=by rw[qv];intro⟨x,y⟩ M N;simp only[A,B,C,wb,wa,qw,z5] at M N;omega
have F:#(optionalPairs L)=b*(a+c):=by rw[o,qs U,qn,qn];change a*b+b*c=b*(a+c);ring
have r:∀D:q0 n,D⊆optionalPairs L->#((O (optionalPairs L)).filter λS=>Disjoint S D)=2^(b*(a+c)- #D):=by
 intro D hD;have V:(O (optionalPairs L)).filter (λS=>Disjoint S D)=(O (optionalPairs L\D)):=by ext S;simp only[wa,wc,subset_sdiff]
 rw[V,qo,qu hD,F]
let i (x:Fin n):=(O (optionalPairs L)).filter λS=>Disjoint S ({x}×ˢB);let f (y:Fin n):=(O (optionalPairs L)).filter λS=>Disjoint S (A×ˢ{y});let g (y:Fin n):=(O (optionalPairs L)).filter λS=>Disjoint S ({y}×ˢC);let k (z:Fin n):=(O (optionalPairs L)).filter λS=>Disjoint S (B×ˢ{z});have Y:(O (optionalPairs L)).filter (λS=>¬d2 L S)⊆(A.biUnion i)∪(B.biUnion f)∪(B.biUnion g)∪(C.biUnion k):=by
 intro S hS;obtain⟨I,T⟩:=J hS;unfold d2 at T;push Not at T;by_cases M:∃x:Fin n,(L x).val=0/\∀y:Fin n,(L y).val=1->(x,y)∉S
 . obtain⟨x,hc,K⟩:=M;refine yb (yb (yb ?_));refine qh ⟨x,Q ⟨ya,hc⟩,?_⟩;refine Q ⟨I,qv.mpr ?_⟩;intro⟨u,v⟩ e j;simp only[B,wb,w6,wa,qw,z5] at j;rcases j with ⟨rfl,hd⟩
   exact K v hd e
 . push Not at M;by_cases N:∃y:Fin n,(L y).val=1/\∀x:Fin n,(L x).val=0->(x,y)∉S
   . obtain⟨y,p,w⟩:=N;refine yb (yb (yc ?_));refine qh ⟨y,Q ⟨ya,p⟩,?_⟩;refine Q ⟨I,qv.mpr ?_⟩;intro⟨u,v⟩ e j;simp only[A,wb,w6,wa,qw,z5] at j;rcases j with ⟨he,rfl⟩
     exact w u he e
   . push Not at N;by_cases Z:∃y:Fin n,(L y).val=1/\∀z:Fin n,(L z).val=2->(y,z)∉S
     . obtain⟨y,p,w⟩:=Z;refine yb (yc ?_);refine qh ⟨y,Q ⟨ya,p⟩,?_⟩;refine Q ⟨I,qv.mpr ?_⟩;intro⟨u,v⟩ e j;simp only[C,wb,w6,wa,qw,z5] at j;rcases j with ⟨rfl,hf⟩
       exact w v hf e
     . push Not at Z;have h4:∃z:Fin n,(L z).val=2/\∀y:Fin n,(L y).val=1->(y,z)∉S:=T M (λy p=>⟨N y p,Z y p⟩);obtain⟨z,hg,W⟩:=h4;refine yc ?_
       refine qh ⟨z,Q ⟨ya,hg⟩,?_⟩;refine Q ⟨I,qv.mpr ?_⟩;intro⟨u,v⟩ e j;simp only[B,wb,w6,wa,qw,z5] at j;rcases j with ⟨hh,rfl⟩
       exact W u hh e
let m:=min (min a b) c;have h6:m<=a:=(min_le_left _ _).trans (min_le_left _ _);have X:m<=b:=(min_le_left _ _).trans (min_le_right _ _);have h7:m<=c:=min_le_right _ _;have E:∀d,m<=d->d<=b*(a+c)->2^(b*(a+c)- d)*2^m<=2^(b*(a+c)):=by intro d hn ho;rw[←yf];exact y0 (by decide) (by omega)
have G:#((O (optionalPairs L)).filter λS=>¬d2 L S)<=(∑x∈A,#(i x))+(∑y∈B,#(f y))+(∑y∈B,#(g y))+(∑z∈C,#(k z)):=by
 calc #((O (optionalPairs L)).filter λS=>¬d2 L S)<=#((A.biUnion i)∪(B.biUnion f)∪(B.biUnion g)∪(C.biUnion k)):=qk Y
  _<=#(A.biUnion i)+#(B.biUnion f)+#(B.biUnion g)+#(C.biUnion k):=by have u1:=qr ((A.biUnion i)∪(B.biUnion f)∪(B.biUnion g)) (C.biUnion k);have u2:=qr ((A.biUnion i)∪(B.biUnion f)) (B.biUnion g);have u3:=qr (A.biUnion i) (B.biUnion f);omega
  _<=_:=by have b1:=qq (s:=A) (t:=i);have b2:=qq (s:=B) (t:=f);have b3:=qq (s:=B) (t:=g);have b4:=qq (s:=C) (t:=k);omega
have hA:(∑x∈A,#(i x))*2^m<=a*2^(b*(a+c)):=by
 rw[wi]
 calc ∑x∈A,#(i x)*2^m<=∑_x∈A,2^(b*(a+c)):=by
       apply qm;intro x K;have q : {x}×ˢB⊆optionalPairs L:=by intro⟨u,v⟩ e;simp only[wb,w6] at e;rw[o];exact yb (q7 ⟨e.1 ▸ K,e.2⟩)
       have P:#({x}×ˢB)=b:=by simp[b,B]
       rw[r _ q,P];have H:b<=b*(a+c):=by have h8:1<=a:=k1.mpr ⟨x,K⟩;nlinarith only[h8]
       exact E b X H
  _=a*2^(b*(a+c)):=by simp[a,A]
have hl:(∑y∈B,#(f y))*2^m<=b*2^(b*(a+c)):=by
 rw[wi]
 calc ∑y∈B,#(f y)*2^m<=∑_y∈B,2^(b*(a+c)):=by
       apply qm;intro y w;have q:A×ˢ{y}⊆optionalPairs L:=by intro⟨u,v⟩ e;simp only[wb,w6] at e;rw[o];exact yb (q7 ⟨e.1,e.2 ▸ w⟩)
       have h9:#(A×ˢ{y})=a:=by simp[a,A]
       rw[r _ q,h9];have h0:a<=b*(a+c):=by have R:1<=b:=k1.mpr ⟨y,w⟩;nlinarith only[R]
       exact E a h6 h0
  _=b*2^(b*(a+c)):=by simp[b,B]
have hm:(∑y∈B,#(g y))*2^m<=b*2^(b*(a+c)):=by
 rw[wi]
 calc ∑y∈B,#(g y)*2^m<=∑_y∈B,2^(b*(a+c)):=by
       apply qm;intro y w;have q : {y}×ˢC⊆optionalPairs L:=by intro⟨u,v⟩ e;simp only[wb,w6] at e;rw[o];exact yc (q7 ⟨e.1 ▸ w,e.2⟩)
       have ha:#({y}×ˢC)=c:=by simp[c,C]
       rw[r _ q,ha];have h5:c<=b*(a+c):=by have R:1<=b:=k1.mpr ⟨y,w⟩;nlinarith only[R]
       exact E c h7 h5
  _=b*2^(b*(a+c)):=by simp[b,B]
have hC:(∑z∈C,#(k z))*2^m<=c*2^(b*(a+c)):=by
 rw[wi]
 calc ∑z∈C,#(k z)*2^m<=∑_z∈C,2^(b*(a+c)):=by
       apply qm;intro z W;have q:B×ˢ{z}⊆optionalPairs L:=by intro⟨u,v⟩ e;simp only[wb,w6] at e;rw[o];exact yc (q7 ⟨e.1,e.2 ▸ W⟩)
       have P:#(B×ˢ{z})=b:=by simp[b,B]
       rw[r _ q,P];have H:b<=b*(a+c):=by have hb:1<=c:=k1.mpr ⟨z,W⟩;nlinarith only[hb]
       exact E b X H
  _=c*2^(b*(a+c)):=by simp[c,C]
calc #((O (optionalPairs L)).filter λS=>¬d2 L S)*2^m<=((∑x∈A,#(i x))+(∑y∈B,#(f y))+(∑y∈B,#(g y))+(∑z∈C,#(k z)))*2^m:=yd G
 _=(∑x∈A,#(i x))*2^m+(∑y∈B,#(f y))*2^m +(∑y∈B,#(g y))*2^m+(∑z∈C,#(k z))*2^m:=by ring
 _<=a*2^(b*(a+c))+b*2^(b*(a+c))+b*2^(b*(a+c))+c*2^(b*(a+c)):=by omega
 _=(a+2*b+c)*2^(b*(a+c)):=by ring}
lemma d7 : ∀ε : ℝ,0 < ε->∀ᶠ n:ℕ in atTop,1 - ε<=(partialOrderCount n:ℝ)/ (q5 n:ℝ):=by{
classical
have hi:∀n:ℕ,q5 n<=partialOrderCount n +∑L:Layering n,#((O (optionalPairs L)).filter λS=>¬d2 L S):=by
 intro n;rw[←d5 n];have l3:∀L:Layering n,#(O (optionalPairs L))=#((O (optionalPairs L)).filter λS=>d2 L S)+#((O (optionalPairs L)).filter λS=>¬d2 L S):=by
  intro L;exact (card_filter_add_card_filter_not (s:=(O (optionalPairs L)))
   (p:=d2 L)).symm
 simp_rw[l3,ys];apply Nat.add_le_add_right;let K:=Σ L:Layering n,{S // S∈(O (optionalPairs L)).filter (d2 L)};let φ : K->{R:Rel n // q4 R}:=λ⟨L,⟨S,hS⟩⟩=>
  ⟨relationFromLayers L S,d1 L S (q8 (J hS).1)⟩
 have hφ : Function.Injective φ:=by
  rintro⟨z,⟨S₁,W⟩⟩ ⟨a,⟨S₂,X⟩⟩ h
  have lo:relationFromLayers z S₁=relationFromLayers a S₂:=yk Subtype.val h;obtain⟨rfl,rfl⟩:=d4
   (q8 (J W).1)
   (q8 (J X).1)
   (J W).2 (J X).2 lo
  rfl
 have Y:∑L:Layering n,#((O (optionalPairs L)).filter (d2 L))=Fintype.card K:=by rw[Fintype.card_sigma];apply wj rfl;intro L _;exact (zl _).symm
 rw[Y,partialOrderCount,Nat.card_eq_fintype_card];exact Fintype.card_le_of_injective φ hφ
have D:∀n:ℕ,16<=n->((∑L:Layering n,#((O (optionalPairs L)).filter λS=>¬d2 L S):ℕ):ℝ)/ (q5 n:ℝ)<=(2*(n:ℝ))/ (2:ℝ)^(n/16)+2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)+((n+1:ℝ)*(2:ℝ)^(2*n))/ (2:ℝ)^(n^2/16):=by
 intro n l2;let d (L:Layering n) (k:ℕ):ℕ:=
  #(yo.filter λx:Fin n=>(L x).val=k)
 let j (L:Layering n):Prop:=
  n/4<=d L 1/\d L 1<=3*n/4/\n/16<=d L 0/\n/16<=d L 2
 let i (L:Layering n):Prop:=¬(n/4<=d L 1/\d L 1<=3*n/4);let e (L:Layering n):Prop:=
  (n/4<=d L 1/\d L 1<=3*n/4)/\¬(n/16<=d L 0/\n/16<=d L 2)
 let nr (L:Layering n):ℕ:=
  #((O (optionalPairs L)).filter λS=>¬d2 L S)
 have hj:∑L:Layering n,nr L <=(∑L∈yo.filter j,nr L)+(∑L∈yo.filter e,#(O (optionalPairs L)))+(∑L∈yo.filter i,#(O (optionalPairs L))):=by
  have u:∑L:Layering n,nr L =(∑L∈yo.filter j,nr L)+(∑L∈yo.filter e,nr L)+(∑L∈yo.filter i,nr L):=by
   have hl:=(sum_filter_add_sum_filter_not (s:=yo)
    (p:=λL=>n/4<=d L 1/\d L 1<=3*n/4) (f:=nr)).symm
   rw[hl];have ho:=(sum_filter_add_sum_filter_not
    (s:=yo.filter λL=>n/4<=d L 1/\d L 1<=3*n/4)
    (p:=λL=>n/16<=d L 0/\n/16<=d L 2) (f:=nr)).symm
   rw[ho];simp only[filter_filter,j,e,i]
   congr 1
   congr 1
   . apply wj _ (λ_ _=>rfl);ext L;simp;tauto
  rw[u];have Z:∀L,nr L<=#(O (optionalPairs L)):=λL =>
   qk (y9)
  have s1:=qm (s:=yo.filter e) (λL _=>Z L);have s2:=qm (s:=yo.filter i) (λL _=>Z L);omega
 have r:∀L:Layering n,#(O (optionalPairs L))=2^(d L 1*(d L 0+d L 2)):=by
  intro L;have h6:d L 0+d L 1+d L 2=n:=by
   let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2;have G:A∪B∪C=yo:=by ext x;simp only[A,B,C,wf,wa,qw,z5,iff_true];have:=(L x).isLt;omega
   have hq:Disjoint A B:=by rw[qv];intro x u c;simp only[A,B,wa,qw,z5] at u c;omega
   have hr:Disjoint (A∪B) C:=by rw[qv];intro x u c;simp only[A,B,C,wf,wa,qw,z5] at u c;omega
   change #A+#B+#C=n;rw[←qs hq,←qs hr,G];simp
  have hf:optionalPairs L =((yo.filter λx:Fin n=>(L x).val=0)×ˢ(yo.filter λx:Fin n=>(L x).val=1))∪((yo.filter λx:Fin n=>(L x).val=1)×ˢ(yo.filter λx:Fin n=>(L x).val=2)):=by ext ⟨x,y⟩;simp only[optionalPairs,wa,qw,z5,wf,wb];have hx:=(L x).isLt;have hy:=(L y).isLt;omega
  have l4:Disjoint
   ((yo.filter λx:Fin n=>(L x).val=0)×ˢ(yo.filter λx:Fin n=>(L x).val=1))
   ((yo.filter λx:Fin n=>(L x).val=1)×ˢ(yo.filter λx:Fin n=>(L x).val=2)):=by
   rw[qv];intro⟨x,y⟩ u c;simp only[wb,wa,qw,z5] at u c;omega
  rw[qo,hf,qs l4,qn,qn]
  congr 1;change d L 0*d L 1+d L 1*d L 2=_;ring
 have w:∀L:Layering n,d L 0+d L 1+d L 2=n:=by
  intro L;let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2;have G:A∪B∪C=yo:=by ext x;simp only[A,B,C,wf,wa,qw,z5,iff_true];have:=(L x).isLt;omega
  have hq:Disjoint A B:=by rw[qv];intro x u c;simp only[A,B,wa,qw,z5] at u c;omega
  have hr:Disjoint (A∪B) C:=by rw[qv];intro x u c;simp only[A,B,C,wf,wa,qw,z5] at u c;omega
  change #A+#B+#C=n;rw[←qs hq,←qs hr,G];simp
 have a5:(∑L∈yo.filter j,nr L)*2^(n/16)<=2*n*q5 n:=by
  rw[wi,←d5 n,yr]
  calc ∑L∈yo.filter j,nr L*2^(n/16)<=∑L∈yo.filter j,2*n*#(O (optionalPairs L)):=by
        apply qm;intro L hL;have hg:=(J hL).2;have hm:n/16<=min (min (d L 0) (d L 1)) (d L 2):=by have u:=hg.1;have c:=hg.2.2.1;have h3:=hg.2.2.2;omega
        have ln:=d6 L;have lr:nr L*2^(n/16)<=nr L*2^min (min (d L 0) (d L 1)) (d L 2):=ye (y0 (by decide) hm);have ls:d L 0+2*d L 1+d L 2<=2*n:=by
         have:=w L;omega
        rw[r L];exact lr.trans (ln.trans (yd ls))
   _<=∑L:Layering n,2*n*#(O (optionalPairs L)):=j4 (y9) (λ_ _ _=>zo _)
 have a6:(∑L∈yo.filter i,#(O (optionalPairs L)))*2^(n^2/16)<=(n+1)*2^(2*n)*q5 n:=by
  have hh:#(yo.filter i)<=2^(2*n):=by
   calc #(yo.filter i)<=#(yo:Finset (Layering n)):=qk (y9)
    _=3^n:=by simp[Layering]
    _<=4^n:=y1 (by decide) n
    _=2^(2*n):=by rw[show (4:ℕ)=2^2 by decide,←yg]
  have l5:∀L∈yo.filter i,#(O (optionalPairs L))*2^(n^2/16)<=q5 n:=by
   intro L hL;have N:¬(n/4<=d L 1/\d L 1<=3*n/4):=(J hL).2;have h6:=w L;have lt:d L 1<=n:=by omega
   have hs:d L 0+d L 2=n-d L 1:=by omega
   rw[r L,hs,←yf];have ht:d L 1*(n-d L 1)+n^2/16<=n^2/4:=by
    have h4:4*(d L 1*(n-d L 1))+n^2/4<=n^2:=by
     have hu:d L 1 < n/4\/3*n/4 < d L 1:=by omega
     zify [lt] at hu ⊢;rcases hu with am|an
     . have hlo':4*(d L 1 : ℤ)<=(n : ℤ):=by omega
       nlinarith only[hlo',kn (4*(d L 1 : ℤ)- (n : ℤ)),show (n^2/4 : ℤ)*4<=(n : ℤ)^2 by omega]
     . have hhi':3*(n : ℤ)<=4*(d L 1 : ℤ):=by omega
       nlinarith only[hhi',kn (4*(d L 1 : ℤ)- 3*(n : ℤ)),show (n^2/4 : ℤ)*4<=(n : ℤ)^2 by omega]
    omega
   exact (y0 (by decide) ht).trans (kx n)
  rw[wi]
  calc ∑L∈yo.filter i,#(O (optionalPairs L))*2^(n^2/16)<=∑_L∈yo.filter i,q5 n:=qm l5
   _=#(yo.filter i)*q5 n:=by simp
   _<=2^(2*n)*q5 n:=yd hh
   _<=(n+1)*2^(2*n)*q5 n:=by have u:2^(2*n)<=(n+1)*2^(2*n):=Nat.le_mul_of_pos_left _ (Nat.succ_pos n);exact yd u
 have ao:((∑L∈yo.filter e,#(O (optionalPairs L)):ℕ):ℝ)<=2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(q5 n:ℝ):=by
  let o (L:Layering n):l n:=yo.filter λx=>(L x).val=1;have P:∀B:l n,n/4<=#B->#B<=3*n/4->(#((yo.filter e).filter λL=>o L=B):ℝ)<=2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(2:ℝ)^(n-#B):=by
   intro B aj ak;let m:=n-#B;have l6:n/4<=m:=by omega
   let v:Finset (l n):=
    (O (Bᶜ)).filter λA=>#A<=m/4\/m-m/4<=#A
   have h7:#((yo.filter e).filter λL=>o L=B)<=#v:=by
    let f:Layering n->l n:=λL=>yo.filter λx=>(L x).val=0;have l7:∀L∈(yo.filter e).filter (λL=>o L=B),f L∈v:=by
     intro L hL;obtain⟨N,V⟩:=J hL;have hbad':=(J N).2;have a7:d L 1=#B:=yk Finset.card V;have h6:=w L;have H:f L⊆Bᶜ:=by intro x hx;have ap:(L x).val=0:=(J hx).2;rw[qx];intro ae;have l8:x∈o L:=V.symm ▸ ae;have aq:(L x).val=1:=(J l8).2;omega
     refine Q ⟨q9 H,?_⟩;have lu:d L 0 < n/16\/d L 2 < n/16:=by
      have:=hbad'.2;omega
     change d L 0<=m/4\/m-m/4<=d L 0;rcases lu with h0|c
     . left;omega
     . right;omega
    have lv:Set.InjOn f ↑((yo.filter e).filter λL=>o L=B):=by
     intro z W a X h5;have l9:o z=B:=(J W).2;have la:o a=B:=(J X).2
     funext x
     apply Fin.ext;have h0:(z x).val=0<->(a x).val=0:=by
      have : x∈f z<->x∈f a:=by rw[h5]
      simpa[f] using this
     have u:(z x).val=1<->(a x).val=1:=by
      have : x∈o z<->x∈o a:=by rw[l9,la]
      simpa[o] using this
     have ar:=(z x).isLt;have as:=(a x).isLt;omega
    exact qy f l7 lv
   have T:#(Bᶜ : l n)=m:=by rw[jl,wt]
   have h8:#v <=(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)+(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k):=by
    have a8:v ⊆((O (Bᶜ)).filter λA=>#A<=m/4)∪((O (Bᶜ)).filter λA=>m-m/4<=#A):=by
     intro A hA;obtain⟨he,a1⟩:=J hA;rcases a1 with u|c
     . exact yb (Q ⟨he,u⟩)
     . exact yc (Q ⟨he,c⟩)
    have F:∀p:ℕ->Prop,[DecidablePred p]->#((O (Bᶜ)).filter λA=>p #A)=∑k∈(yp (m+1)).filter p,m.choose k:=by
     intro p _;rw[j0,←qz (g:=Finset.card)
      (t:=(yp (m+1)).filter p) (λA hA=>by
       obtain⟨he,hp⟩:=J hA;refine Q ⟨w7.mpr ?_,hp⟩
       have:=qk (q8 he)
       omega)]
     apply wj rfl;intro k hk;have hp:p k:=(J hk).2;have h5:((O (Bᶜ)).filter λA=>p #A).filter (λA=>#A=k)=(Bᶜ).powersetCard k:=by
      ext A;simp only[wa,wc,w8];constructor
      . rintro⟨⟨H,_⟩,rfl⟩;exact⟨H,rfl⟩
      . rintro⟨H,rfl⟩;exact⟨⟨H,hp⟩,rfl⟩
     rw[qp,y7,mul_one,h5,wp,T]
    calc #v<=#(((O (Bᶜ)).filter λA=>#A<=m/4)∪((O (Bᶜ)).filter λA=>m-m/4<=#A)):=qk a8
     _<=#((O (Bᶜ)).filter λA=>#A<=m/4)+#((O (Bᶜ)).filter λA=>m-m/4<=#A):=qr _ _
     _=_:=by rw[F (·<=m/4),F (m-m/4<=·)]
   have M:∀S:ℕ,S^4*27^m<=16^m*(2^m)^4->(S:ℝ)<=((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(2:ℝ)^m:=by
    intro S hS;have lx:(S:ℝ)^4<=(16/27:ℝ)^m*((2:ℝ)^m)^4:=by
     have u:(S:ℝ)^4*(27:ℝ)^m<=(16:ℝ)^m*((2:ℝ)^m)^4:=by exact_mod_cast hS
     rw[div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℝ) < 27^m)];exact u
    have lb:(16/27:ℝ)^m<=(16/27:ℝ)^(n/4):=pow_le_pow_of_le_one (by norm_num) (by norm_num) l6;have a9:(S:ℝ)^4 <=(((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(2:ℝ)^m)^4:=by rw[mul_pow,←Real.rpow_natCast (((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)) 4,←js (by positivity)];norm_num;exact lx.trans (mul_le_mul_of_nonneg_right lb (by positivity))
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) a9
   have au:=M _ (kz m);have av:=M _ (d0 m);have af:(#((yo.filter e).filter λL=>o L=B):ℝ)<=((∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k:ℕ):ℝ)+((∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k:ℕ):ℝ):=by exact_mod_cast h7.trans h8
   linarith
  rw[←qz (g:=o) (t:=yo)
   (λ_ _=>ya)]
  push_cast;have h9:∀B:l n,∑L∈(yo.filter e).filter (λL=>o L=B),(#(O (optionalPairs L)):ℝ)<=2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*((2:ℝ)^(n-#B)*(2:ℝ)^(#B*(n-#B))):=by
   intro B;by_cases E:n/4<=#B/\#B<=3*n/4
   . have hv:∑L∈(yo.filter e).filter (λL=>o L=B),
      (#(O (optionalPairs L)):ℝ)=
      ∑_L∈(yo.filter e).filter (λL=>o L=B),(2:ℝ)^(#B*(n-#B)):=by
      apply wj rfl;intro L hL;have hm:o L=B:=(J hL).2;have hB:d L 1=#B:=yk Finset.card hm;have h6:=w L;have hs:d L 0+d L 2=n-#B:=by omega
      rw[r L,hB,hs];push_cast;rfl
     rw[hv,qp,nsmul_eq_mul]
     calc (#((yo.filter e).filter λL=>o L=B):ℝ)*(2:ℝ)^(#B*(n-#B))<=(2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(2:ℝ)^(n-#B))*(2:ℝ)^(#B*(n-#B)):=mul_le_mul_of_nonneg_right (P B E.1 E.2) (by positivity)
      _=_:=by ring
   . have ly:(yo.filter e).filter (λL=>o L=B)=∅:=by
      ext L;simp only[wa,qw,z5,w0,iff_false]
      rintro⟨N,V⟩
      have hB:d L 1=#B:=yk Finset.card V;exact E (hB ▸ N.1)
     rw[ly,jx];positivity
  calc ∑B:l n,∑L∈(yo.filter e).filter (λL=>o L=B),(#(O (optionalPairs L)):ℝ)<=∑B:l n,2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*((2:ℝ)^(n-#B)*(2:ℝ)^(#B*(n-#B))):=qm λB _=>h9 B
   _=2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*∑B:l n,(2:ℝ)^(n-#B)*(2:ℝ)^(#B*(n-#B)):=by rw[yr]
   _=2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(q5 n:ℝ):=by
    congr 1
    have ha:∑B:l n,2^(n-#B)*2^(#B*(n-#B))=q5 n:=by
     rw[←qz (g:=Finset.card) (t:=yp (n+1))
      (λB _=>w7.mpr (z1 (by simpa using B.card_le_univ)))]
     unfold q5;apply wj rfl;intro b _;have hc:∑B∈yo.filter (λB:l n=>#B=b),2^(n-#B)*2^(#B*(n-#B))=∑_B∈yo.filter (λB:l n=>#B=b),2^(n-b)*2^(b*(n-b)):=wj rfl λB hB=>by rw[(J hB).2]
     rw[hc,qp,y7];have lc:#(yo.filter (λB:l n=>#B=b))=n.choose b:=by
      have h5:yo.filter (λB:l n=>#B=b)=(q2 n).powersetCard b:=by ext B;simp[mem_powersetCard]
      rw[h5,wp,wq,wt]
     rw[lc,z4]
    exact_mod_cast ha
 have U:(0:ℝ) < (q5 n:ℝ):=by exact_mod_cast kv n
 rw[kj U];have hz:((∑L:Layering n,nr L:ℕ):ℝ)<=((∑L∈yo.filter j,nr L:ℕ):ℝ)+((∑L∈yo.filter e,#(O (optionalPairs L)):ℕ):ℝ)+((∑L∈yo.filter i,#(O (optionalPairs L)):ℕ):ℝ):=by exact_mod_cast hj
 have ag:((∑L∈yo.filter j,nr L:ℕ):ℝ)<=(2*(n:ℝ))/ (2:ℝ)^(n/16)*(q5 n:ℝ):=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℝ) < (2:ℝ)^(n/16))];have : ((∑L∈yo.filter j,nr L:ℕ):ℝ)*(2:ℝ)^(n/16)<=2*(n:ℝ)*(q5 n:ℝ):=by exact_mod_cast a5
  linarith
 have ah:((∑L∈yo.filter i,#(O (optionalPairs L)):ℕ):ℝ)<=((n+1:ℝ)*(2:ℝ)^(2*n))/ (2:ℝ)^(n^2/16)*(q5 n:ℝ):=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℝ) < (2:ℝ)^(n^2/16))];have : ((∑L∈yo.filter i,#(O (optionalPairs L)):ℕ):ℝ)*(2:ℝ)^(n^2/16)<=(n+1:ℝ)*(2:ℝ)^(2*n)*(q5 n:ℝ):=by exact_mod_cast a6
  linarith
 calc ((∑L:Layering n,nr L:ℕ):ℝ)<=_:=hz
  _<=(2*(n:ℝ))/ (2:ℝ)^(n/16)*(q5 n:ℝ)+2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)*(q5 n:ℝ)+((n+1:ℝ)*(2:ℝ)^(2*n))/ (2:ℝ)^(n^2/16)*(q5 n:ℝ):=by linarith
  _=_:=by ring
have ld:Tendsto (λn:ℕ=>(2*(n:ℝ))/ (2:ℝ)^(n/16)) atTop (nhds 0):=by
 have lf:Tendsto (λn:ℕ=>((n:ℝ):ℝ)/ ((2:ℝ)^(1/16:ℝ))^n) atTop (nhds 0):=by have aa:(1:ℝ) < (2:ℝ)^(1/16:ℝ):=Real.one_lt_rpow (by norm_num) (by norm_num);simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 aa
 have l0:Tendsto (λn:ℕ=>(4:ℝ)*((n:ℝ)/ ((2:ℝ)^(1/16:ℝ))^n)) atTop (nhds 0):=by simpa using lf.const_mul 4
 refine squeeze_zero (λn=>by positivity) (λn=>?_) l0
 have I:((2:ℝ)^(1/16:ℝ))^n<=2*(2:ℝ)^(n/16):=by
  rw[←Real.rpow_natCast ((2:ℝ)^(1/16:ℝ)) n,←js (by norm_num)];have ab:(1/16:ℝ)*(n:ℝ)<=(n/16:ℕ)+1:=by
   have ha:n < 16*(n/16+1):=by omega
   have ac:(n:ℝ) < 16*((n/16:ℕ)+1):=by exact_mod_cast ha
   linarith
  calc (2:ℝ)^((1/16:ℝ)*(n:ℝ))<=(2:ℝ)^(((n/16:ℕ):ℝ)+1):=zs (by norm_num) ab
   _=(2:ℝ)^((n/16:ℕ):ℝ)*(2:ℝ)^(1:ℝ):=jd (by norm_num) _ _
   _=2*(2:ℝ)^(n/16):=by rw[Real.rpow_natCast,Real.rpow_one];ring
 rw[mul_div_assoc',ki (by positivity) (by positivity)];have : 2*(n:ℝ)*((2:ℝ)^(1/16:ℝ))^n<=2*(n:ℝ)*(2*(2:ℝ)^(n/16)):=jf I (by positivity);linarith
have lg:Tendsto (λn:ℕ=>2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)) atTop (nhds 0):=by
 have l1:Tendsto (λn:ℕ=>n/4) atTop atTop:=by
  rw[tendsto_atTop_atTop];intro b;refine⟨4*b,λn hn=>by omega⟩
 have I:Tendsto (λk:ℕ=>(16/27:ℝ)^k) atTop (nhds 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num);have lh:=I.comp l1;have li:Tendsto (λx:ℝ=>x^((1:ℝ)/ 4)) (nhds 0) (nhds 0):=by have hc:=(Real.continuous_rpow_const (q:=(1:ℝ)/ 4) (by norm_num)).continuousAt (x:=(0:ℝ));simpa[Real.zero_rpow (by norm_num:((1:ℝ)/ 4)≠0)] using hc.tendsto
 simpa using (li.comp lh).const_mul 2
have lj:Tendsto (λn:ℕ=>((n+1:ℝ)*(2:ℝ)^(2*n))/ (2:ℝ)^(n^2/16))
 atTop (nhds 0):=by
 have lk:Tendsto (λn:ℕ=>((n+1:ℝ))/ (2:ℝ)^n) atTop (nhds 0):=by
  have u:Tendsto (λn:ℕ=>(n:ℝ)/ (2:ℝ)^n) atTop (nhds 0):=by simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num:(1:ℝ) < 2)
  have c:Tendsto (λn:ℕ=>(1:ℝ)/ (2:ℝ)^n) atTop (nhds 0):=by
   simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)<=1/2)
    (by norm_num:(1/2:ℝ) < 1))
  simpa[add_div] using u.add c
 refine squeeze_zero' (Eventually.of_forall λn=>by positivity) ?_ lk
 filter_upwards [jc 64] with n hn
 have ht:3*n<=n^2/16:=by
  have aw:48*n<=n^2:=by nlinarith only[hn]
  omega
 have I:(2:ℝ)^(2*n)*(2:ℝ)^n<=(2:ℝ)^(n^2/16):=by rw[←yf];exact pow_le_pow_right₀ (by norm_num) (by omega)
 rw[ki (by positivity) (by positivity)]
 calc (n+1:ℝ)*(2:ℝ)^(2*n)*(2:ℝ)^n=(n+1:ℝ)*((2:ℝ)^(2*n)*(2:ℝ)^n):=by ring
  _<=(n+1:ℝ)*(2:ℝ)^(n^2/16):=jf I (by positivity)
have hb:Tendsto (λn:ℕ =>
 (2*(n:ℝ))/ (2:ℝ)^(n/16)+
 2*((16/27:ℝ)^(n/4))^((1:ℝ)/ 4)+
 ((n+1:ℝ)*(2:ℝ)^(2*n))/ (2:ℝ)^(n^2/16)) atTop (nhds 0):=by
 simpa using (ld.add lg).add lj
intro ε hε;have ad:=(tendsto_order.mp hb).2 ε hε;filter_upwards [ad,jc 16] with n hlt_n l2
have U:(0:ℝ) < (q5 n:ℝ):=by exact_mod_cast kv n
have ll:(q5 n:ℝ)<=(partialOrderCount n:ℝ)+((∑L:Layering n,#((O (optionalPairs L)).filter λS=>¬d2 L S):ℕ):ℝ):=by exact_mod_cast hi n
have l1:1<=(partialOrderCount n:ℝ)/ (q5 n:ℝ)+((∑L:Layering n,#((O (optionalPairs L)).filter λS=>¬d2 L S):ℕ):ℝ)/ (q5 n:ℝ):=by rw[←add_div,le_div_iff₀ U,one_mul];exact ll
have ln:=(D n l2).trans hlt_n.le;linarith}
abbrev d8 (n:ℕ):=Fin n × Fin n
def d9 (n:ℕ):Finset (d8 n):=yo.filter λe:d8 n=>e.1 < e.2
lemma da (n:ℕ):2*#(d9 n)+n=n^2:=by{
let i:=(d9 n).image λe:d8 n=>(e.2,e.1);let g:=(q2 n).image λx=>(x,x);have f:#i=#(d9 n):=by apply card_image_of_injective;intro a b h;exact Prod.ext (yk Prod.snd h) (yk Prod.fst h)
have d:#g=n:=by rw[card_image_of_injective _ (λa b h=>yk Prod.fst h),wq,wt]
have z:Disjoint (d9 n) i:=by rw[qv];intro e w y;obtain⟨e',m,rfl⟩:=qi y;have r:e'.2 < e'.1:=(J w).2;have t:e'.1 < e'.2:=(J m).2;exact lt_asymm r t
have c:Disjoint (d9 n∪i) g:=by
 rw[qv];intro e w o;obtain⟨x,_,rfl⟩:=qi o;rcases qc w with r|t
 . exact lt_irrefl x (J r).2
 . obtain⟨e',m,q⟩:=qi t;have E:e'.2=x:=yk Prod.fst q;have F:e'.1=x:=yk Prod.snd q
   have:=(J m).2
   omega
have j:d9 n∪i∪g=yo:=by
 ext ⟨u,v⟩;simp only[wf,qw,iff_true];rcases lt_trichotomy u v with p|rfl|D
 . exact yh (yh (Q ⟨ya,p⟩))
 . exact yi (qj ⟨u,ya,rfl⟩)
 . exact yh (yi (qj ⟨(v,u),
    Q ⟨ya,D⟩,rfl⟩))
have k:=yk Finset.card j;rw[qs c,qs z,f,d,wq,Fintype.card_prod,wt] at k;nlinarith only[k]}
lemma db (n:ℕ):#(d9 n)<=n^2/2:=by
 have:=da n
 omega
def dc {n:ℕ} (P:Rel n) (u v:Fin n):Prop:=P u v=true/\u≠v/\∀w:Fin n,P u w=true->P w v=true->w=u\/w=v
noncomputable def dd {n:ℕ} (P:Rel n):Finset (d8 n):=by
 classical
 exact (d9 n).filter λe=>dc P e.1 e.2\/dc P e.2 e.1
inductive _zS18|mk
lemma de {n:ℕ} (P:Rel n):dd P⊆d9 n:=by
 classical
 unfold dd;exact y9
def df {n:ℕ} (A:Finset (d8 n)):Finset (Fin n × Fin n × Fin n):=yo.filter λt =>
 t.1 < t.2.1/\t.2.1 < t.2.2/\(t.1,t.2.1)∈A/\(t.2.1,t.2.2)∈A/\(t.1,t.2.2)∈A
lemma dg {n:ℕ} {P:Rel n} (t:q4 P): df (dd P)=∅:=by{
classical
rw[zf];intro⟨u,v,w⟩ D;obtain⟨_,q,r,e,f,j⟩:=J D;have x:dc P u v\/dc P v u:=by unfold dd at e;exact (J e).2
have y:dc P v w\/dc P w v:=by unfold dd at f;exact (J f).2
have z:dc P u w\/dc P w u:=by unfold dd at j;exact (J j).2
have d:u≠v:=q.ne;have g:v≠w:=r.ne;have i:u≠w:=(q.trans r).ne;have k:∀a b c:Fin n,a≠b->b≠c->P a b=true->P b c=true->¬dc P a c:=by
 intro a b c o p e f E;rcases E.2.2 b e f with rfl|rfl
 . exact o rfl
 . exact p rfl
have m:∀a b c:Fin n,a≠b->P a b=true->P b c=true->P c a=true->False:=by intro a b c o e f j;exact o (t.2 a b e (t.1.2 b c a f j))
rcases x with e|e<;>rcases y with f|f<;>rcases z with j|j
. exact k u v w d g e.1 f.1 j
. exact m u v w d e.1 f.1 j.1
. exact k u w v i g.symm j.1 f.1 e
. exact k w u v i.symm d j.1 e.1 f
. exact k v u w d.symm i e.1 j.1 f
. exact k v w u g i.symm f.1 j.1 e
. exact m v u w d.symm e.1 j.1 f.1
. exact k w v u g.symm d.symm f.1 e.1 j}
def dh {n:ℕ} (P:Rel n) (x:Fin n):ℕ:=#(yo.filter λy:Fin n=>P y x=true)
lemma di {n:ℕ} {P:Rel n} (e:q4 P) {u v:Fin n} (d:P u v=true) (f:u≠v): dh P u < dh P v:=by
 apply card_lt_card;rw[ssubset_iff_subset_ne];refine⟨λx hx=>Q ⟨ya,e.1.2 x u v (J hx).2 d⟩,λheq=>?_⟩;have g:v∈yo.filter (λy:Fin n=>P y v=true):=Q ⟨ya,e.1.1 v⟩;rw[←heq] at g;exact f (e.2 u v d (J g).2)
lemma dj {n:ℕ} {P:Rel n} (E:q4 P): ∃r:Equiv.Perm (Fin n),∀u v:Fin n,P u v=true->u≠v->r u < r v:=by{
let d:Fin n->ℕ:=λx=>n*dh P x+x.val;have y:Function.Injective d:=by
 intro a b k;have F:=a.isLt;have G:=b.isLt;have q:0 < n:=by omega
 have H:d a/n=dh P a:=by dsimp[d];rw[Nat.mul_add_div q,Nat.div_eq_of_lt F,add_zero]
 have I:d b/n=dh P b:=by dsimp[d];rw[Nat.mul_add_div q,Nat.div_eq_of_lt G,add_zero]
 have K:dh P a=dh P b:=by rw[←H,←I,k]
 have c:a.val=b.val:=by dsimp[d] at k;nlinarith only[k,K]
 exact Fin.ext c
let S:Finset ℕ:=yo.image d;have z:#S=n:=by rw[card_image_of_injective _ y,wq,wt]
let e:Fin n ↪o ℕ:=S.orderEmbOfFin z;have g:∀x:Fin n,∃i:Fin n,e i=d x:=by
 intro x;have L:d x∈S:=qj ⟨x,ya,rfl⟩;have p:d x∈Set.range e:=by rw[range_orderEmbOfFin];exact L
 exact p
let j:Fin n->Fin n:=λx=>Classical.choose (g x);have f:∀x:Fin n,e (j x)=d x:=λx=>zg (g x);have m:Function.Injective j:=by intro a b k;exact y (by rw[←f a,←f b,k])
let r:Equiv.Perm (Fin n):=Equiv.ofBijective j (Finite.injective_iff_bijective.mp m);refine⟨r,λu v huv hne=>?_⟩;have t:d u < d v:=by have D:=di E huv hne;have M:=u.isLt;have c:=v.isLt;dsimp[d];nlinarith only[D,M,c]
have w:e (r u) < e (r v):=by change e (j u) < e (j v);rw[f u,f v];exact t
exact e.lt_iff_lt.mp w}
lemma dk {n:ℕ} {P:Rel n} (g:q4 P) (u v:Fin n):P u v=true<->Relation.ReflTransGen (dc P) u v:=by{
constructor
. intro o;suffices ∀d:ℕ,∀a b:Fin n,P a b=true->dh P b-dh P a<=d->Relation.ReflTransGen (dc P) a b from this (dh P v-dh P u) u v o le_rfl;intro d;induction d with
  |zero =>
   intro a b i t;by_cases f:a=b
   . subst f;exact Relation.ReflTransGen.refl
   . have x:=di g i f;omega
  |succ d ih =>
   intro a b i t;by_cases f:a=b
   . subst f;exact Relation.ReflTransGen.refl
   . by_cases e:dc P a b
     . exact Relation.ReflTransGen.single e
     . unfold dc at e;push Not at e;obtain⟨w,j,k,q,m⟩:=e i f;have y:=di g j (Ne.symm q);have z:=di g k m;exact (ih a w j (by omega)).trans (ih w b k (by omega))
. intro r;induction r with
  |refl=>exact g.1.1 u
  |tail _ hstep ih=>exact g.1.2 _ _ _ ih hstep.1}
lemma dl {n:ℕ} {e f:Rel n} (m:q4 e) (o:q4 f) {g:Equiv.Perm (Fin n)} (hπ₁ : ∀u v,e u v=true->u≠v->g u < g v) (hπ₂ : ∀u v,f u v=true->u≠v->g u < g v) (q:dd e=dd f):e=f:=by{
have i:∀u v:Fin n,dc e u v<->dc f u v:=by
 classical
 intro u v;have k:∀(P:Rel n),(∀a b,P a b=true->a≠b->g a < g b)->(dc P u v<->(u≠v/\(if u < v then (u,v) else (v,u))∈dd P/\g u < g v)):=by
  intro P hπ;constructor
  . intro d;refine⟨d.2.1,?_,hπ u v d.1 d.2.1⟩;unfold dd;split_ifs with hlt
    . exact Q ⟨Q ⟨ya,hlt⟩,yh d⟩
    . have r:v < u:=lt_of_le_of_ne (not_lt.mp hlt) d.2.1.symm;exact Q ⟨Q ⟨ya,r⟩,yi d⟩
  . rintro⟨hne,hmem,hltπ⟩
    unfold dd at hmem;split_ifs at hmem with hlt
    . rcases (J hmem).2 with d|d
      . exact d
      . exact yj (hπ v u d.1 d.2.1) (lt_asymm hltπ)
    . rcases (J hmem).2 with d|d
      . exact yj (hπ v u d.1 d.2.1) (lt_asymm hltπ)
      . exact d
 rw[k e hπ₁,k f hπ₂,q]
funext u v
apply z6.mpr;rw[dk m u v,dk o u v];have j:dc e=dc f:=funext λa=>funext λb=>propext (i a b);rw[j]}
lemma dm {n:ℕ} (C:Finset (d8 n)) [DecidablePred λP:Rel n=>q4 P/\dd P⊆C] : #((q1 n).filter λP=>q4 P/\dd P⊆C)<=n.factorial*2^#C:=by{
classical
let S:=(q1 n).filter λP=>q4 P/\dd P⊆C;let T:=(yo:Finset (Equiv.Perm (Fin n)))×ˢO C;let f:Rel n->Equiv.Perm (Fin n)× Finset (d8 n):=λP =>
 if k:q4 P then (Classical.choose (dj k),dd P)
 else (Equiv.refl _,∅)
have g:∀P∈S,f P∈T:=by intro P k;obtain⟨r,m⟩:=(J k).2;simp only[f,dif_pos r,T,wb,qw,z5,wc];exact m
have j:Set.InjOn f ↑S:=by intro u o v q i;have d:=(J o).2.1;have e:=(J q).2.1;simp only[f,dif_pos d,dif_pos e,yx] at i;obtain⟨hπeq,t⟩:=i;have hπ₁:=zg (dj d);have hπ₂:=zg (dj e);rw[←hπeq] at hπ₂;exact dl d e hπ₁ hπ₂ t
calc #S<=#T:=qy f g j
 _=n.factorial*2^#C:=by simp[T,card_product,card_powerset,Fintype.card_perm,Fintype.card_fin]}
def dn {n:ℕ} (e:d8 n) (t:Fin n × Fin n × Fin n):Prop:=e=(t.1,t.2.1)\/e=(t.2.1,t.2.2)\/e=(t.1,t.2.2)
instance {n:ℕ} (e:d8 n):DecidablePred (dn e):=λ_ =>
 inferInstanceAs (Decidable (_\/_\/_))
def dp {n:ℕ} (A:Finset (d8 n)) (e:d8 n):ℕ:=#((df A).filter (dn e))
lemma dq {n:ℕ} (A:Finset (d8 n)): ∑e∈A,dp A e=3*#(df A):=by{
unfold dp;have g:∑e∈A,#((df A).filter (dn e))=∑e∈A,∑t∈df A,if dn e t then 1 else 0:=wj rfl λe _=>by rw[j0,sum_filter]
rw[g,sum_comm];have d:∀t∈df A,∑e∈A,(if dn e t then 1 else 0)=3:=by
 intro⟨u,v,w⟩ q;obtain⟨_,f,o,r,x,y⟩:=J q;rw[←yt];have i:A.filter (λe=>dn e (u,v,w))={(u,v),(v,w),(u,w)}:=by
  ext e;rw[wa];simp only[dn,w5,w6];exact⟨And.right,λh=>by
   rcases h with rfl|rfl|rfl
   . exact⟨r,yh rfl⟩
   . exact⟨x,yi (yh rfl)⟩
   . exact⟨y,yi (yi rfl)⟩⟩
 rw[i];have j:(u,v)≠(v,w):=λh=>f.ne (yk Prod.fst h);have k:(u,v)≠(u,w):=λh=>o.ne (yk Prod.snd h);have m:(v,w)≠(u,w):=λh=>f.ne.symm (yk Prod.fst h);rw[zd (by simp[j,k]),zd (by simp[m]),card_singleton]
rw[wj rfl d,qp,y7,z3]}
def dr {n:ℕ} (e:d8 n) (t:Fin n × Fin n × Fin n):d8 n × d8 n:=if e=(t.1,t.2.1) then ((t.2.1,t.2.2),(t.1,t.2.2)) else if e=(t.2.1,t.2.2) then ((t.1,t.2.1),(t.1,t.2.2)) else ((t.1,t.2.1),(t.2.1,t.2.2))
def ds {n:ℕ} (e:d8 n) (t:Fin n × Fin n × Fin n):Finset (d8 n × d8 n):=
 let p:=dr e t
 {p,(p.2,p.1)}
lemma dt {n:ℕ} {d e:Fin n × Fin n × Fin n} (L:d.1 < d.2.1/\d.2.1 < d.2.2) (M:e.1 < e.2.1/\e.2.1 < e.2.2) {a b:d8 n} (r:a≠b) (t:dn a d) (y:dn b d) (z:dn a e) (c:dn b e):d=e:=by{
rcases d with ⟨g,i,j⟩
rcases e with ⟨k,q,m⟩
dsimp only[dn] at t y z c;dsimp only at L M;have o:∀(u v w:Fin n),(a=(u,v)\/a=(v,w)\/a=(u,w))->(b=(u,v)\/b=(v,w)\/b=(u,w))->∀x:Fin n,(x=a.1\/x=a.2\/x=b.1\/x=b.2)<->(x=u\/x=v\/x=w):=by
 intro u v w N P x;rcases N with rfl|rfl|rfl<;>rcases P with rfl|rfl|rfl<;>dsimp only
 . exact yj rfl r
 . exact⟨by rintro (rfl|rfl|rfl|rfl)<;>simp,by rintro (rfl|rfl|rfl)<;>simp⟩
 . exact⟨by rintro (rfl|rfl|rfl|rfl)<;>simp,by rintro (rfl|rfl|rfl)<;>simp⟩
 . exact⟨by rintro (rfl|rfl|rfl|rfl)<;>simp,by rintro (rfl|rfl|rfl)<;>simp⟩
 . exact yj rfl r
 . exact⟨by rintro (rfl|rfl|rfl|rfl)<;>simp,by rintro (rfl|rfl|rfl)<;>simp⟩
 . exact⟨by rintro (rfl|rfl|rfl|rfl)<;>simp,by rintro (rfl|rfl|rfl)<;>simp⟩
 . exact⟨by rintro (rfl|rfl|rfl|rfl)<;>simp,by rintro (rfl|rfl|rfl)<;>simp⟩
 . exact yj rfl r
have f:∀x:Fin n,(x=g\/x=i\/x=j)<->(x=k\/x=q\/x=m):=λx =>
 (o g i j t y x).symm.trans (o k q m z c x)
have p:g=k:=by
 have F:=(f g).mp (yh rfl);have G:=(f k).mpr (yh rfl);rcases F with rfl|rfl|rfl<;>rcases G with h|h|h<;>first | rfl|omega
have D:j=m:=by
 have H:=(f j).mp (yi (yi rfl));have I:=(f m).mpr (yi (yi rfl));rcases H with rfl|rfl|rfl<;>rcases I with h|h|h<;>first | rfl|omega
subst p;subst D;have E:i=q:=by
 have K:=(f i).mp (yi (yh rfl));rcases K with h|h|h<;>first | exact h|omega
subst E;rfl}
lemma du {n:ℕ} {A:Finset (d8 n)} {e:d8 n} {t:Fin n × Fin n × Fin n} (q:t∈df A) (r:dn e t):
 let p:=dr e t
 p.1∈A.erase e/\p.2∈A.erase e/\p.1≠p.2/\dn p.1 t/\dn p.2 t:=by{
rcases t with ⟨u,v,w⟩
obtain⟨_,i,j,k,m,o⟩:=J q;have d:(u,v)≠(v,w):=λh=>i.ne (yk Prod.fst h);have f:(u,v)≠(u,w):=λh=>j.ne (yk Prod.snd h);have g:(v,w)≠(u,w):=λh=>i.ne.symm (yk Prod.fst h);rcases r with rfl|rfl|rfl
. simp[dr,dn,d.symm,f.symm,g,m,o]
. simp[dr,dn,d,d.symm,f,g.symm,k,o]
. simp[dr,dn,f,f.symm,g,g.symm,d,k,m]}
def dv {n:ℕ} (F:Finset (d8 n × d8 n)) (A:Finset (d8 n)) (e:d8 n):ℕ:=#(A.filter λe'=>(e,e')∈F)
inductive _zS36|mk
def dw {n:ℕ} (F:Finset (d8 n × d8 n)) (A:Finset (d8 n)): Finset (d8 n × d8 n):=F.filter λp=>p.1∈A/\p.2∈A
structure dx (n:ℕ) where
 A:Finset (d8 n)
 F:Finset (d8 n × d8 n)
 S₁:Finset (d8 n)
 S₂:Finset (d8 n)
noncomputable def dy {n:ℕ} (D:ℕ) (st:dx n) (h:∃e∈st.A,D<=dv st.F st.A e):d8 n:=Classical.choose h
noncomputable def dz {n:ℕ} (st:dx n) (h:st.A.Nonempty):d8 n:=Classical.choose (je st.A (dp st.A) h)
lemma r0 {n:ℕ} {A:Finset (d8 n)} {e:ℕ} (h:e < #(df A)):A.Nonempty:=by
 by_contra d;rw[not_nonempty_iff_eq_empty] at d;have f:df A=∅:=by rw[d];ext ⟨u,v,w⟩;simp[df]
 rw[f,card_empty] at h;exact Nat.not_lt_zero e h
noncomputable def r5 {n:ℕ} (Tlim D:ℕ) (oracle:Finset (d8 n)) (st:dx n):dx n:=if h2:∃e∈st.A,D<=dv st.F st.A e then
 let e:=dy D st h2
 if e∈oracle then r5 Tlim D oracle ⟨(st.A.erase e)\(st.A.filter λe'=>(e,e')∈st.F),st.F,st.S₁,insert e st.S₂⟩
 else r5 Tlim D oracle ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩
 else if h1:Tlim < #(df st.A) then
  let e:=dz st (r0 h1)
  if e∈oracle then
   let newF:=((df st.A).filter (dn e)).biUnion (ds e)
   r5 Tlim D oracle ⟨st.A.erase e,st.F∪newF,insert e st.S₁,st.S₂⟩
  else r5 Tlim D oracle ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩
 else st
termination_by #(st.A)
decreasing_by
 · exact lt_of_le_of_lt (qk w3)
    (zz (zg h2).1)
 · exact zz (zg h2).1
 · exact zz
    (zg (je st.A (dp st.A)
     (r0 h1))).1
 · exact zz
    (zg (je st.A (dp st.A)
     (r0 h1))).1
structure r6 {n:ℕ} (Tlim D:ℕ) (G:Finset (d8 n)) (st:dx n):Prop where
 A_sub:st.A⊆d9 n
 S1_sub:st.S₁⊆G
 S2_sub:st.S₂⊆G
 disj_S1:Disjoint st.S₁ st.A
 disj_S2:Disjoint st.S₂ st.A
 cover_G:G⊆st.A∪st.S₁∪st.S₂
 F_symm:∀p∈st.F,(p.2,p.1)∈st.F
 F_irrefl:∀p∈st.F,p.1≠p.2
 F_forbid:∀p∈st.F,¬(p.1∈G/\p.2∈G)
 F_from_S1:∀p∈st.F,∃t:Fin n × Fin n × Fin n,t.1 < t.2.1/\t.2.1 < t.2.2/\dn p.1 t/\dn p.2 t/\∃e∈st.S₁,dn e t/\e≠p.1/\e≠p.2
 deg_le:∀e∈st.A,dv st.F st.A e<=D
 F_loss:#(st.F)- #(dw st.F st.A)<=2*D*(#(d9 n)- #(st.A))
 S2_drop:st.S₂.card*(D+1)<=#(d9 n)- #(st.A)
 F_gain:st.S₁.card*(12*Tlim)<=#(st.F)*n^2
lemma r7 {n:ℕ} {F:Finset (d8 n × d8 n)} {A K:Finset (d8 n)} {D:ℕ} (g:∀p∈F,(p.2,p.1)∈F) (i:∀e∈A,dv F A e<=D) (x:K⊆A): #(dw F A)- #(dw F (A\K))<=2*D*#K:=by{
classical
have q:dw F (A\K)⊆dw F A:=by intro p u;obtain⟨b,v,w⟩:=J u;exact Q ⟨b,(qa v).1,(qa w).1⟩
rw[←qu q];let d (e:d8 n):=(A.filter λe'=>(e,e')∈F).image λe'=>(e,e');let f (e:d8 n):=(A.filter λe'=>(e,e')∈F).image λe'=>(e',e);have r:dw F A\dw F (A\K)⊆K.biUnion d∪K.biUnion f:=by
 intro p u;obtain⟨v,w⟩:=qa u;obtain⟨j,m,o⟩:=J v;by_cases k:p.1∈K
 . exact yb (qh ⟨p.1,k,
    qj ⟨p.2,Q ⟨o,j⟩,rfl⟩⟩)
 . have y:p.2∈K:=by
    by_contra t;exact w (Q ⟨j,qb ⟨m,k⟩,qb ⟨o,t⟩⟩)
   exact yc (qh ⟨p.2,y,qj ⟨p.1,Q ⟨m,g p j⟩,rfl⟩⟩)
have z:#(K.biUnion d)<=D*#K:=by
 calc #(K.biUnion d)<=∑e∈K,#(d e):=qq
  _<=∑_e∈K,D:=qm λe he =>
   (j7).trans (i e (x he))
  _=D*#K:=by rw[qp,y7,z3]
have a:#(K.biUnion f)<=D*#K:=by
 calc #(K.biUnion f)<=∑e∈K,#(f e):=qq
  _<=∑_e∈K,D:=qm λe he =>
   (j7).trans (i e (x he))
  _=D*#K:=by rw[qp,y7,z3]
calc #(dw F A\dw F (A\K))<=#(K.biUnion d∪K.biUnion f):=qk r
 _<=#(K.biUnion d)+#(K.biUnion f):=qr _ _
 _<=D*#K+D*#K:=z0 z a
 _=2*D*#K:=by ring}
lemma r8 {n:ℕ} {F:Finset (d8 n × d8 n)} {A:Finset (d8 n)} {D:ℕ} (d:∀e∈A,dv F A e<=D):#(dw F A)<=D*#A:=by{
classical
have f:dw F A⊆A.biUnion (λe=>(A.filter λe'=>(e,e')∈F).image λe'=>(e,e')):=by intro p k;obtain⟨g,i,j⟩:=J k;exact qh ⟨p.1,i,qj ⟨p.2,Q ⟨j,g⟩,rfl⟩⟩
calc #(dw F A)<=∑e∈A,#((A.filter λe'=>(e,e')∈F).image λe'=>(e,e')):=(qk f).trans qq
 _<=∑_e∈A,D:=qm λe he=>(j7).trans (d e he)
 _=D*#A:=by rw[qp,y7,z3]}
lemma r9 {n:ℕ} (g D:ℕ) {G:Finset (d8 n)} (_hGsub:G⊆d9 n) (ax:df G=∅) (st:dx n) (d:r6 g D G st):
 let res:=r5 g D G st
 r6 g D G res/\
 #(df res.A)<=g/\
 r5 g D (res.S₁∪res.S₂) st=res:=by
 classical
 induction hcard:#(st.A) using Nat.strong_induction_on generalizing st with
 |h m ih =>
  dsimp only;rw[r5];by_cases q:∃e∈st.A,D<=dv st.F st.A e
  . simp only[dif_pos q];let e:=dy D st q;have R:e∈st.A:=(zg q).1;have ak:D<=dv st.F st.A e:=(zg q).2;by_cases H:e∈G
    . have heG':dy D st q∈G:=H;simp only[if_pos heG'];let N:=st.A.filter λe'=>(e,e')∈st.F;let K:=insert e N;let A':=(st.A.erase e)\N;have ho:A'=st.A\K:=by
       ext x;simp only[A',K,wd,w4,w5,ku];tauto
      have U:K⊆st.A:=insert_subset R (y9);have lr:e∉N:=by intro h;exact d.F_irrefl (e,e) (J h).2 rfl
      have be:D+1<=#K:=by rw[zd lr];exact k7 ak
      have l4:#A' < m:=by
       rw[←hcard];exact lt_of_le_of_lt (qk w3)
        (zz R)
      have f:A'⊆st.A:=λx S=>mem_of_mem_erase (qa S).1;have hinv':r6 g D G ⟨A',st.F,st.S₁,insert e st.S₂⟩:=by
       refine⟨f.trans d.A_sub,d.S1_sub,insert_subset H d.S2_sub,d.disj_S1.mono_right f,?_,?_,d.F_symm,d.F_irrefl,d.F_forbid,d.F_from_S1,?_,?_,?_,d.F_gain⟩
       . rw[disjoint_insert_left];exact⟨λh=>(w4.mp (qa h).1).1 rfl,d.disj_S2.mono_right f⟩
       . intro x ha;have S:=d.cover_G ha;simp only[wf,w5] at S ⊢;rcases S with (hv|hf)|hg
         . by_cases hq:x=e
           . exact yi (yh hq)
           . have hxN:x∉N:=λh=>d.F_forbid (e,x) (J h).2 ⟨H,ha⟩;exact yh (yh (qb ⟨w4.mpr ⟨hq,hv⟩,hxN⟩))
         . exact yh (yi hf)
         . exact yi (yi hg)
       . intro x S
         calc dv st.F A' x<=dv st.F st.A x:=qk (filter_subset_filter _ f)
          _<=D:=d.deg_le x (f S)
       . have h4:=r7 d.F_symm d.deg_le U;rw[←ho] at h4;have W:#A'+#K=#(st.A):=by
          rw[ho,j5 U]
         have V:#(st.A)<=#(d9 n):=qk d.A_sub;have hm:=d.F_loss;have h8:#(dw st.F A')<=#(dw st.F st.A):=qk λp hp=>by
          obtain⟨hF,r,q⟩:=J hp;exact Q ⟨hF,f r,f q⟩
         have hb:#(dw st.F st.A)<=#(st.F):=qk (y9);have h5:#(d9 n)- #A'=(#(d9 n)- #(st.A))+#K:=by omega
         dsimp only;rw[h5,Nat.mul_add];omega
       . dsimp only;have lf:e∉st.S₂:=zp.mp d.disj_S2 R;rw[zd lf,Nat.add_mul,one_mul];have W:#A'+#K=#(st.A):=by
          rw[ho,j5 U]
         have V:#(st.A)<=#(d9 n):=qk d.A_sub;have l5:=d.S2_drop;omega
      obtain⟨i,E,P⟩:=ih #A' l4 _ hinv' rfl;refine⟨i,E,?_⟩;have T:e∈(r5 g D G ⟨A',st.F,st.S₁,insert e st.S₂⟩).S₁ ∪(r5 g D G ⟨A',st.F,st.S₁,insert e st.S₂⟩).S₂:=by
       have a3:∀(st0:dx n),st0.S₂⊆(r5 g D G st0).S₂:=by
        intro st0;induction h0:#(st0.A) using Nat.strong_induction_on generalizing st0 with
        |h k ih0 =>
         unfold r5;by_cases L:∃e0∈st0.A,D<=dv st0.F st0.A e0
         . simp only[dif_pos L];have lg:dy D st0 L∈st0.A:=(zg L).1;by_cases b:dy D st0 L∈G
           . simp only[if_pos b];let st':dx n:=
              ⟨st0.A.erase (dy D st0 L) \ st0.A.filter λe'=>(dy D st0 L,e')∈st0.F,st0.F,st0.S₁,insert (dy D st0 L) st0.S₂⟩
             have c:#(st'.A) < k:=by
              rw[←h0];exact lt_of_le_of_lt (qk w3)
               (zz lg)
             exact (jv _ _).trans (ih0 #(st'.A) c st' rfl)
           . simp only[if_neg b];let st':dx n:=⟨st0.A.erase (dy D st0 L),st0.F,st0.S₁,st0.S₂⟩;have c:#(st'.A) < k:=by
              rw[←h0];exact zz lg
             exact ih0 #(st'.A) c st' rfl
         . simp only[dif_neg L];by_cases a:g < #(df st0.A)
           . simp only[dif_pos a];have lh:dz st0 (r0 a)∈st0.A:=(zg (je st0.A (dp st0.A)
              (r0 a))).1
             by_cases b:dz st0 (r0 a)∈G
             . simp only[if_pos b];let st':dx n:=
                ⟨st0.A.erase (dz st0 (r0 a)),st0.F∪((df st0.A).filter
                 (dn (dz st0 (r0 a)))).biUnion
                 (ds (dz st0 (r0 a))),
                 insert (dz st0 (r0 a)) st0.S₁,st0.S₂⟩
               have c:#(st'.A) < k:=by rw[←h0];exact zz lh
               exact ih0 #(st'.A) c st' rfl
             . simp only[if_neg b];let st':dx n:=
                ⟨st0.A.erase (dz st0 (r0 a)),st0.F,st0.S₁,st0.S₂⟩
               have c:#(st'.A) < k:=by rw[←h0];exact zz lh
               exact ih0 #(st'.A) c st' rfl
           . simp only[dif_neg a];exact j8 _
       exact yc (a3 _ (j6 e st.S₂))
      dsimp only[e,A',N] at T
      conv_lhs=>unfold r5
      simp only[dif_pos q,if_pos T];exact P
    . have heG':dy D st q∉G:=H;simp only[if_neg heG'];have l4:#(st.A.erase e) < m:=by
       rw[←hcard];exact zz R
      have f:st.A.erase e⊆st.A:=erase_subset e st.A;have hinv':r6 g D G ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩:=by
       refine⟨f.trans d.A_sub,d.S1_sub,d.S2_sub,d.disj_S1.mono_right f,d.disj_S2.mono_right f,?_,d.F_symm,d.F_irrefl,d.F_forbid,d.F_from_S1,?_,?_,?_,d.F_gain⟩
       . intro x ha;have S:=d.cover_G ha;simp only[wf] at S ⊢;rcases S with (hv|hf)|hg
         . exact yh (yh (w4.mpr ⟨λh=>H (h ▸ ha),hv⟩))
         . exact yh (yi hf)
         . exact yi hg
       . intro x S;exact (qk (filter_subset_filter _ f)).trans
          (d.deg_le x (f S))
       . have U:({e}:Finset (d8 n))⊆st.A:=singleton_subset_iff.mpr R;have h4:=r7 d.F_symm d.deg_le U;rw[sdiff_singleton_eq_erase,card_singleton,mul_one] at h4;have W:#(st.A.erase e)+1=#(st.A):=j1 R;have V:#(st.A)<=#(d9 n):=qk d.A_sub;have hm:=d.F_loss;have h8:#(dw st.F (st.A.erase e))<=#(dw st.F st.A):=qk λp hp=>by
          obtain⟨hF,r,q⟩:=J hp;exact Q ⟨hF,f r,f q⟩
         have hb:#(dw st.F st.A)<=#(st.F):=qk (y9);have h5:#(d9 n)- #(st.A.erase e)=(#(d9 n)- #(st.A))+1:=by omega
         dsimp only;rw[h5,Nat.mul_add,mul_one];omega
       . dsimp only;have W:#(st.A.erase e)+1=#(st.A):=j1 R;have V:#(st.A)<=#(d9 n):=qk d.A_sub;have l5:=d.S2_drop;omega
      obtain⟨i,E,P⟩:=ih _ l4 _ hinv' rfl;refine⟨i,E,?_⟩;have M:e∉(r5 g D G ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩).S₁ ∪(r5 g D G ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩).S₂:=by
       intro b;rcases qc b with r|lp
       . exact H (i.S1_sub r)
       . exact H (i.S2_sub lp)
      dsimp only[e] at M
      conv_lhs=>unfold r5
      simp only[dif_pos q,if_neg M];exact P
  . simp only[dif_neg q];have lp:∀x∈st.A,dv st.F st.A x < D:=λx S =>
     yn λhd=>q ⟨x,S,hd⟩
    by_cases r:g < #(df st.A)
    . simp only[dif_pos r];have ab:st.A.Nonempty:=by
       by_contra li;rw[not_nonempty_iff_eq_empty] at li;have ay:df st.A=∅:=by rw[li];ext ⟨u,v,w⟩;simp[df]
       rw[ay,card_empty] at r;omega
      let e:=dz st ab;have lj:=zg (je st.A (dp st.A) ab);have R:e∈st.A:=lj.1;have al:∀x∈st.A,dp st.A x<=dp st.A e:=lj.2;have l4:#(st.A.erase e) < m:=by rw[←hcard];exact zz R
      have f:st.A.erase e⊆st.A:=erase_subset e st.A;by_cases H:e∈G
      . have heG':dz st (r0 r)∈G:=H;simp only[if_pos heG'];let lk:=(df st.A).filter (dn e);let o:=lk.biUnion (ds e);have hc:∀p∈o,p.1∈st.A.erase e/\p.2∈st.A.erase e/\p.1≠p.2:=by
         intro p hp;obtain⟨t,ht,I⟩:=qg hp;have hr:=(J ht).1;have hte:=(J ht).2;have j:=du hr hte;simp only[ds,w5,w6] at I;rcases I with rfl|rfl
         . exact⟨j.1,j.2.1,j.2.2.1⟩
         . exact⟨j.2.1,j.1,j.2.2.1.symm⟩
        have ll:∀p∈o,(p.2,p.1)∈o:=by
         intro p hp;obtain⟨t,ht,I⟩:=qg hp;refine qh ⟨t,ht,?_⟩;simp only[ds,w5,w6] at I ⊢;rcases I with rfl|rfl
         . exact yi rfl
         . exact yh rfl
        have Z:Disjoint st.F o:=by
         rw[qv];intro p ah ar;obtain⟨z,a6,a7,a1,a2,lx,a8,as,ly,lz⟩:=d.F_from_S1 p ah;obtain⟨Y,hk,lq⟩:=qg ar;obtain⟨h9,hh⟩:=J hk;obtain⟨_,a9,aa,_,_,_⟩:=J h9;have j:=du h9 hh;have h6:dn p.1 Y/\dn p.2 Y/\e≠p.1/\e≠p.2:=by
          simp only[ds,w5,w6] at lq;rcases lq with rfl|rfl
          . exact⟨j.2.2.2.1,j.2.2.2.2,
             (w4.mp j.1).1.symm,(w4.mp j.2.1).1.symm⟩
          . exact⟨j.2.2.2.2,j.2.2.2.1,
             (w4.mp j.2.1).1.symm,(w4.mp j.1).1.symm⟩
         have ls:z=Y:=dt ⟨a6,a7⟩ ⟨a9,aa⟩
          (d.F_irrefl p ah) a1 a2 h6.1 h6.2.1
         subst ls;have az:p.1≠p.2:=d.F_irrefl p ah;have lt:lx=e:=by
          rcases a1 with r1|r1|r1<;>rcases a2 with r2|r2|r2 <;> rcases as with r3|r3|r3<;>rcases hh with r4|r4|r4 <;> first | exact r3.trans r4.symm|exact yj (r1.trans r2.symm) az | exact yj (r3.trans r1.symm) ly|exact yj (r3.trans r2.symm) lz | exact yj (r4.trans r1.symm) h6.2.2.1 | exact yj (r4.trans r2.symm) h6.2.2.2
         exact qv.mp d.disj_S1 a8 (lt ▸ R)
        have lm:#o=2*#lk:=by
         have hpw:Set.PairwiseDisjoint (lk:Set (Fin n × Fin n × Fin n)) (ds e):=by
          intro z l9 Y hk hne;rw[Function.onFun,qv];intro p hz l0;obtain⟨l1,la⟩:=J l9;obtain⟨h9,hh⟩:=J hk;obtain⟨_,lb,lc,_,_,_⟩:=J l1;obtain⟨_,ld,le,_,_,_⟩:=J h9;have X:=du l1 la;have he:=du h9 hh;have l6:dn p.1 z/\dn p.2 z/\p.1≠p.2:=by
           simp only[ds,w5,w6] at hz;rcases hz with rfl|rfl
           . exact⟨X.2.2.2.1,X.2.2.2.2,X.2.2.1⟩
           . exact⟨X.2.2.2.2,X.2.2.2.1,X.2.2.1.symm⟩
          have a0:dn p.1 Y/\dn p.2 Y:=by
           simp only[ds,w5,w6] at l0;rcases l0 with rfl|rfl
           . exact⟨he.2.2.2.1,he.2.2.2.2⟩
           . exact⟨he.2.2.2.2,he.2.2.2.1⟩
          exact hne (dt ⟨lb,lc⟩ ⟨ld,le⟩ l6.2.2
           l6.1 l6.2.1 a0.1 a0.2)
         rw[card_biUnion hpw];have ac:∀t∈lk,#(ds e t)=2:=by intro t ht;have j:=du (J ht).1 (J ht).2;dsimp only[ds];rw[zd,card_singleton];simp only[w6];intro h;exact j.2.2.1 (yk Prod.fst h)
         rw[wj rfl ac,qp,y7,z3]
        have hj:∀x∈st.A.erase e,dv o (st.A.erase e) x<=1:=by
         intro x S;rw[dv,card_le_one];intro ai au aj av;have am:=(J au).2;have an:=(J av).2;obtain⟨z,l9,hz⟩:=qg am;obtain⟨Y,hk,l0⟩:=qg an;obtain⟨l1,la⟩:=J l9;obtain⟨h9,hh⟩:=J hk;obtain⟨_,lb,lc,_,_,_⟩:=J l1;obtain⟨_,ld,le,_,_,_⟩:=J h9;have X:=du l1 la;have he:=du h9 hh;have hq:x≠e:=(w4.mp S).1;dsimp only[ds] at hz l0;simp only[w5,w6] at hz l0;have ao:dn x z:=by
          rcases hz with r|r
          . have hs:x=(dr e z).1:=yk Prod.fst r;rw[hs];exact X.2.2.2.1
          . have hs:x=(dr e z).2:=yk Prod.fst r;rw[hs];exact X.2.2.2.2
         have ap:dn x Y:=by
          rcases l0 with q|q
          . have hu:x=(dr e Y).1:=yk Prod.fst q;rw[hu];exact he.2.2.2.1
          . have hu:x=(dr e Y).2:=yk Prod.fst q;rw[hu];exact he.2.2.2.2
         have ls:z=Y:=dt ⟨lb,lc⟩ ⟨ld,le⟩ hq
          ao la ap hh
         subst ls;rcases hz with r|r<;>rcases l0 with q|q
         . have ad:ai=(dr e z).2:=yk Prod.snd r;have ae:aj=(dr e z).2:=yk Prod.snd q;exact ad.trans ae.symm
         . have hs:x=(dr e z).1:=yk Prod.fst r;have hu:x=(dr e z).2:=yk Prod.fst q;exact yj (hs.symm.trans hu) X.2.2.1
         . have hs:x=(dr e z).2:=yk Prod.fst r;have hu:x=(dr e z).1:=yk Prod.fst q;exact yj (hu.symm.trans hs) X.2.2.1
         . have ad:ai=(dr e z).1:=yk Prod.snd r;have ae:aj=(dr e z).1:=yk Prod.snd q;exact ad.trans ae.symm
        have hinv':r6 g D G ⟨st.A.erase e,st.F∪o,insert e st.S₁,st.S₂⟩:=by
         refine⟨f.trans d.A_sub,insert_subset H d.S1_sub,d.S2_sub,?_,d.disj_S2.mono_right f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
         . rw[disjoint_insert_left];exact⟨notMem_erase e st.A,d.disj_S1.mono_right f⟩
         . intro x ha;have S:=d.cover_G ha;simp only[wf,w5] at S ⊢;rcases S with (hv|hf)|hg
           . by_cases hq:x=e
             . exact yh (yi (yh hq))
             . exact yh (yh (w4.mpr ⟨hq,hv⟩))
           . exact yh (yi (yi hf))
           . exact yi hg
         . intro p hp;rcases qc hp with hF|hN
           . exact yb (d.F_symm p hF)
           . exact yc (ll p hN)
         . intro p hp;rcases qc hp with hF|hN
           . exact d.F_irrefl p hF
           . exact (hc p hN).2.2
         . intro p hp ⟨b1,b2⟩;rcases qc hp with hF|hN
           . exact d.F_forbid p hF ⟨b1,b2⟩
           . obtain⟨t,ht,I⟩:=qg hN;obtain⟨hr,l2⟩:=J ht;obtain⟨_,hn,l3,_,_,_⟩:=J hr;have j:=du hr l2;have ln:t∈df G:=by
              rcases t with ⟨u,v,w⟩
              dsimp only[dn] at l2;dsimp only[ds] at I;simp only[w5,w6] at I;have lu:(u,v)≠(v,w):=λh=>hn.ne (yk Prod.fst h);have lv:(u,v)≠(u,w):=λh=>l3.ne (yk Prod.snd h);have b0:(v,w)≠(u,w):=λh=>hn.ne.symm (yk Prod.fst h);have af:(u,v)∈G/\(v,w)∈G/\(u,w)∈G:=by
               rcases l2 with hl|hl|hl
               . rw[hl] at I H;simp only[dr,↓reduceIte] at I;rcases I with rfl|rfl<;>exact⟨H,by assumption,by assumption⟩
               . rw[hl] at I H;simp only[dr,lu.symm,↓reduceIte] at I;rcases I with rfl|rfl<;>exact⟨by assumption,H,by assumption⟩
               . rw[hl] at I H;simp only[dr,lv.symm,b0.symm,↓reduceIte] at I;rcases I with rfl|rfl<;>exact⟨by assumption,by assumption,H⟩
              exact Q ⟨ya,hn,l3,af.1,af.2.1,af.2.2⟩
             rw[ax] at ln;exact w0 _ ln
         . intro p hp;rcases qc hp with hF|hN
           . obtain⟨t,hn,l3,r,q,lx,b3,b4,lu,lv⟩:=d.F_from_S1 p hF;exact⟨t,hn,l3,r,q,lx,j2 b3,b4,lu,lv⟩
           . obtain⟨t,ht,I⟩:=qg hN;obtain⟨hr,l2⟩:=J ht;obtain⟨_,hn,l3,_,_,_⟩:=J hr;have j:=du hr l2;simp only[ds,w5,w6] at I;rcases I with rfl|rfl
             . exact⟨t,hn,l3,j.2.2.2.1,j.2.2.2.2,e,j6 e st.S₁,
                l2,(w4.mp j.1).1.symm,(w4.mp j.2.1).1.symm⟩
             . exact⟨t,hn,l3,j.2.2.2.2,j.2.2.2.1,e,j6 e st.S₁,
                l2,(w4.mp j.2.1).1.symm,(w4.mp j.1).1.symm⟩
         . intro x S;have aq:dv (st.F∪o) (st.A.erase e) x <=dv st.F (st.A.erase e) x+dv o (st.A.erase e) x:=by
            unfold dv
            calc #((st.A.erase e).filter λe'=>(x,e')∈st.F∪o)<=#(((st.A.erase e).filter λe'=>(x,e')∈st.F)∪((st.A.erase e).filter λe'=>(x,e')∈o)):=by
                  apply qk;intro y hy;obtain⟨aw,hyU⟩:=J hy;rcases qc hyU with hF|hN
                  . exact yb (Q ⟨aw,hF⟩)
                  . exact yc (Q ⟨aw,hN⟩)
             _<=_:=qr _ _
           have h16:dv st.F (st.A.erase e) x < D:=lt_of_le_of_lt (qk (filter_subset_filter _ f))
            (lp x (f S))
           have h17:=hj x S;dsimp only;omega
         ·
           dsimp only;have lw:dw (st.F∪o) (st.A.erase e)=dw st.F (st.A.erase e)∪o:=by
            ext p;simp only[dw,wa,wf];constructor
            . rintro⟨hF|hN,r,q⟩
              . exact yh ⟨hF,r,q⟩
              . exact yi hN
            . rintro (⟨hF,r,q⟩|hN)
              . exact⟨yh hF,r,q⟩
              . exact⟨yi hN,(hc p hN).1,(hc p hN).2.1⟩
           have l7:Disjoint (dw st.F (st.A.erase e)) o:=Z.mono_left (y9);rw[qs Z,lw,qs l7,Nat.add_sub_add_right];have U:({e}:Finset (d8 n))⊆st.A:=singleton_subset_iff.mpr R;have h4:=r7 d.F_symm d.deg_le U;rw[sdiff_singleton_eq_erase,card_singleton,mul_one] at h4;have W:#(st.A.erase e)+1=#(st.A):=j1 R;have V:#(st.A)<=#(d9 n):=qk d.A_sub;have hm:=d.F_loss;have h8:#(dw st.F (st.A.erase e))<=#(dw st.F st.A):=qk λp hp=>by
            obtain⟨hF,r,q⟩:=J hp;exact Q ⟨hF,f r,f q⟩
           have hb:#(dw st.F st.A)<=#(st.F):=qk (y9);have h5:#(d9 n)- #(st.A.erase e)=(#(d9 n)- #(st.A))+1:=by omega
           rw[h5,Nat.mul_add,mul_one];omega
         . dsimp only;have W:#(st.A.erase e)+1=#(st.A):=j1 R;have V:#(st.A)<=#(d9 n):=qk d.A_sub;have l5:=d.S2_drop;omega
         ·
           have lo:e∉st.S₁:=zp.mp d.disj_S1 R;rw[zd lo,qs Z,Nat.add_mul,one_mul,Nat.add_mul];have l8:12*g<=#o*n^2:=by
            have a4:3*#(df st.A)<=#(st.A)*dp st.A e:=by
             rw[←dq st.A]
             calc ∑x∈st.A,dp st.A x<=∑_x∈st.A,dp st.A e:=qm al
              _=#(st.A)*dp st.A e:=by rw[qp,y7]
            have V:2*#(st.A)<=n^2:=by
             have:=qk d.A_sub
             have:=da n
             omega
            have ag:#o=2*dp st.A e:=lm;rw[ag]
            calc 12*g<=12*#(df st.A):=by omega
             _=4*(3*#(df st.A)):=by ring
             _<=4*(#(st.A)*dp st.A e):=wy 4 a4
             _=2*dp st.A e*(2*#(st.A)):=by ring
             _<=2*dp st.A e*n^2:=ye V
           exact z0 d.F_gain l8
        obtain⟨i,E,P⟩:=ih _ l4 _ hinv' rfl;refine⟨i,E,?_⟩;have T:e∈(r5 g D G ⟨st.A.erase e,st.F∪o,insert e st.S₁,st.S₂⟩).S₁ ∪(r5 g D G ⟨st.A.erase e,st.F∪o,insert e st.S₁,st.S₂⟩).S₂:=by
         have a5:∀(st0:dx n),st0.S₁⊆(r5 g D G st0).S₁:=by
          intro st0;induction h0:#(st0.A) using Nat.strong_induction_on generalizing st0 with
          |h k ih0 =>
           unfold r5;by_cases L:∃e0∈st0.A,D<=dv st0.F st0.A e0
           . simp only[dif_pos L];have lg:dy D st0 L∈st0.A:=(zg L).1;by_cases b:dy D st0 L∈G
             . simp only[if_pos b];let st':dx n:=
                ⟨st0.A.erase (dy D st0 L) \ st0.A.filter λe'=>(dy D st0 L,e')∈st0.F,st0.F,st0.S₁,insert (dy D st0 L) st0.S₂⟩
               have c:#(st'.A) < k:=by
                rw[←h0];exact lt_of_le_of_lt (qk w3)
                 (zz lg)
               exact ih0 #(st'.A) c st' rfl
             . simp only[if_neg b];let st':dx n:=⟨st0.A.erase (dy D st0 L),st0.F,st0.S₁,st0.S₂⟩;have c:#(st'.A) < k:=by
                rw[←h0];exact zz lg
               exact ih0 #(st'.A) c st' rfl
           . simp only[dif_neg L];by_cases a:g < #(df st0.A)
             . simp only[dif_pos a];have lh:dz st0 (r0 a)∈st0.A:=(zg (je st0.A (dp st0.A)
                (r0 a))).1
               by_cases b:dz st0 (r0 a)∈G
               . simp only[if_pos b];let st':dx n:=
                  ⟨st0.A.erase (dz st0 (r0 a)),st0.F∪((df st0.A).filter
                   (dn (dz st0 (r0 a)))).biUnion
                   (ds (dz st0 (r0 a))),
                   insert (dz st0 (r0 a)) st0.S₁,st0.S₂⟩
                 have c:#(st'.A) < k:=by rw[←h0];exact zz lh
                 exact (jv _ _).trans (ih0 #(st'.A) c st' rfl)
               . simp only[if_neg b];let st':dx n:=
                  ⟨st0.A.erase (dz st0 (r0 a)),st0.F,st0.S₁,st0.S₂⟩
                 have c:#(st'.A) < k:=by rw[←h0];exact zz lh
                 exact ih0 #(st'.A) c st' rfl
             . simp only[dif_neg a];exact j8 _
         exact yb (a5 _ (j6 e st.S₁))
        dsimp only[e,o,lk] at T
        conv_lhs=>unfold r5
        simp only[dif_neg q,dif_pos r,if_pos T];exact P
      . have heG':dz st (r0 r)∉G:=H;simp only[if_neg heG'];have hinv':r6 g D G ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩:=by
         refine⟨f.trans d.A_sub,d.S1_sub,d.S2_sub,d.disj_S1.mono_right f,d.disj_S2.mono_right f,?_,d.F_symm,d.F_irrefl,d.F_forbid,d.F_from_S1,?_,?_,?_,d.F_gain⟩
         . intro x ha;have S:=d.cover_G ha;simp only[wf] at S ⊢;rcases S with (hv|hf)|hg
           . exact yh (yh (w4.mpr ⟨λh=>H (h ▸ ha),hv⟩))
           . exact yh (yi hf)
           . exact yi hg
         . intro x S;exact (qk (filter_subset_filter _ f)).trans
            (d.deg_le x (f S))
         . have U:({e}:Finset (d8 n))⊆st.A:=singleton_subset_iff.mpr R;have h4:=r7 d.F_symm d.deg_le U;rw[sdiff_singleton_eq_erase,card_singleton,mul_one] at h4;have W:#(st.A.erase e)+1=#(st.A):=j1 R;have V:#(st.A)<=#(d9 n):=qk d.A_sub;have hm:=d.F_loss;have h8:#(dw st.F (st.A.erase e))<=#(dw st.F st.A):=qk λp hp=>by
            obtain⟨hF,r,q⟩:=J hp;exact Q ⟨hF,f r,f q⟩
           have hb:#(dw st.F st.A)<=#(st.F):=qk (y9);have h5:#(d9 n)- #(st.A.erase e)=(#(d9 n)- #(st.A))+1:=by omega
           dsimp only;rw[h5,Nat.mul_add,mul_one];omega
         . dsimp only;have W:#(st.A.erase e)+1=#(st.A):=j1 R;have V:#(st.A)<=#(d9 n):=qk d.A_sub;have l5:=d.S2_drop;omega
        obtain⟨i,E,P⟩:=ih _ l4 _ hinv' rfl;refine⟨i,E,?_⟩;have M:e∉(r5 g D G ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩).S₁ ∪(r5 g D G ⟨st.A.erase e,st.F,st.S₁,st.S₂⟩).S₂:=by
         intro b;rcases qc b with h1'|lp
         . exact H (i.S1_sub h1')
         . exact H (i.S2_sub lp)
        dsimp only[e] at M
        conv_lhs=>unfold r5
        simp only[dif_neg q,dif_pos r,if_neg M];exact P
    . simp only[dif_neg r];refine⟨d,not_lt.mp r,?_⟩
      conv_lhs=>unfold r5
      simp only[dif_neg q,dif_neg r]
def ra {n:ℕ} (C:Finset (d8 n)) (v:Fin n):ℕ:=#((df C).filter λt=>t.1=v\/t.2.1=v\/t.2.2=v)
lemma rb {n:ℕ} (C:Finset (d8 n)): ∑v:Fin n,ra C v=3*#(df C):=by{
classical
unfold ra;have g:∑v:Fin n,#((df C).filter λt=>t.1=v\/t.2.1=v\/t.2.2=v)=∑v:Fin n,∑t∈df C,if t.1=v\/t.2.1=v\/t.2.2=v then 1 else 0:=wj rfl λv _=>by rw[j0,sum_filter]
rw[g,sum_comm];have d:∀t∈df C,∑v:Fin n,(if t.1=v\/t.2.1=v\/t.2.2=v then 1 else 0)=3:=by
 intro⟨u,v,w⟩ o;obtain⟨_,e,f,_,_,_⟩:=J o;rw[←yt];have i:(q2 n).filter (λx=>u=x\/v=x\/w=x)={u,v,w}:=by ext x;simp only[wa,qw,z5,w5,w6];tauto
 rw[i];have j:u≠v:=e.ne;have k:u≠w:=(e.trans f).ne;have m:v≠w:=f.ne;rw[zd (by simp[j,k]),zd (by simp[m]),card_singleton]
rw[wj rfl d,qp,y7,z3]}
def rc {n:ℕ} (C:Finset (d8 n)) (X:l n):Finset (d8 n):=C.filter λe=>e.1∈X/\e.2∈X
def rd {n:ℕ} (C:Finset (d8 n)) (X Y:l n):Finset (d8 n):=C.filter λe=>(e.1∈X/\e.2∈Y)\/(e.1∈Y/\e.2∈X)
def re {n:ℕ} (C:Finset (d8 n)) (v:Fin n):ℕ:=#(C.filter λe=>e.1=v\/e.2=v)
def rf {n:ℕ} (C:Finset (d8 n)) (v:Fin n):l n:=yo.filter λu=>(u,v)∈C\/(v,u)∈C
lemma rg {n:ℕ} {C:Finset (d8 n)} (q:C⊆d9 n) (v:Fin n):#(rf C v)=re C v:=by{
classical
let i:d8 n->Fin n:=λe=>if e.1=v then e.2 else e.1;have r:∀e∈C.filter (λe=>e.1=v\/e.2=v),i e∈rf C v:=by
 intro⟨a,b⟩ p;obtain⟨j,k|m⟩:=J p
 . dsimp only at k;subst k;simp only[i,↓reduceIte,rf,wa,qw,z5];exact yi j
 . dsimp only at m;subst m;have o:a≠b:=((J (q j)).2).ne;simp only[i,o,↓reduceIte,rf,wa,qw,z5];exact yh j
have c:Set.InjOn i ↑(C.filter (λe=>e.1=v\/e.2=v)):=by
 intro⟨D,E⟩ F ⟨G,H⟩ I g;obtain⟨w,x⟩:=J F;obtain⟨y,z⟩:=J I;have d:D < E:=(J (q w)).2;have f:G < H:=(J (q y)).2;dsimp only[i] at g;rcases x with rfl|rfl<;>rcases z with rfl|rfl
 . simp only[↓reduceIte] at g;subst g;rfl
 . simp only[↓reduceIte,f.ne] at g;subst g;exact yj d (lt_asymm f)
 . simp only[↓reduceIte,d.ne] at g;subst g;exact yj d (lt_asymm f)
 . simp only[d.ne,f.ne,↓reduceIte] at g;subst g;rfl
have t:∀u∈rf C v,∃e∈C.filter (λe=>e.1=v\/e.2=v),i e=u:=by
 intro u K;rcases (J K).2 with k|m
 . have o:u≠v:=((J (q k)).2).ne;exact⟨(u,v),Q ⟨k,yi rfl⟩,by simp[i,o]⟩
 . exact⟨(v,u),Q ⟨m,yh rfl⟩,by simp[i]⟩
exact (card_bij (λe _=>i e) r (λ_ k _ m eq=>c k m eq)
 (λu K=>by obtain⟨e,p,rfl⟩:=t u K;exact⟨e,p,rfl⟩)).symm}
lemma rh {n:ℕ} {C:Finset (d8 n)} (S:C⊆d9 n) (M:ℕ) (hM:0 < M): ∃X:l n,
 let b0:=#((q2 n).filter λv=>M < ra C v)
 b0*M<=3*#(df C)/\
 #C<=n^2/4+M+b0*n/\
 #(rc C X)+#(rc C Xᶜ)+#C <=n^2/4+2*M+2*b0*n:=by{
classical
let B0:l n:=yo.filter λv=>M < ra C v;have hm:#B0*M<=3*#(df C):=by
 rw[←rb C]
 calc #B0*M=∑_v∈B0,M:=by rw[qp,y7]
  _<=∑v∈B0,ra C v:=qm λv hv=>(J hv).2.le
  _<=∑v:Fin n,ra C v:=j4 (y9) (λ_ _ _=>zo _)
let V':l n:=B0ᶜ;let H:Finset (d8 n):=rc C V';have j:H⊆C:=y9;have d:H⊆d9 n:=j.trans S;have l1:#C<=#H+#B0*n:=by
 have hp:C\H⊆B0.biUnion (λv=>C.filter λe=>e.1=v\/e.2=v):=by
  intro e F;obtain⟨o,h7⟩:=qa F;have hq:¬(e.1∈V'/\e.2∈V'):=λh=>h7 (Q ⟨o,h⟩);by_cases g:e.1∈B0
  . exact qh ⟨e.1,g,Q ⟨o,yh rfl⟩⟩
  . have i:e.2∈B0:=by
     by_contra i;exact hq ⟨qx.mpr g,qx.mpr i⟩
    exact qh ⟨e.2,i,Q ⟨o,yi rfl⟩⟩
 have K:∀v:Fin n,re C v<=n:=λv=>by
  rw[←rg S v];exact (zt _)
 have E:#(C\H)<=#B0*n:=by
  calc #(C\H)<=∑v∈B0,re C v:=(qk hp).trans qq
   _<=∑_v∈B0,n:=qm λv _=>K v
   _=#B0*n:=by rw[qp,y7]
 rw[qu j] at E
 have:=qk j
 omega
by_cases Z:V'.Nonempty
. obtain⟨vstar,G,I⟩:=je V' (re H) Z;let X:l n:=rf H vstar;have hX_sub_V':X⊆V':=by
   intro u hu;rcases (J hu).2 with g|i
   . exact (J g).2.1
   . exact (J i).2.2
  let B:l n:=V' \ X;have hr:#(rc H X)<=M:=by
   have L:ra C vstar<=M:=by have N:vstar∉B0:=qx.mp G;simp only[B0,wa,qw,z5,not_lt] at N;exact N
   let x:d8 n->Fin n × Fin n × Fin n:=λe =>
    if vstar < e.1 then (vstar,e.1,e.2)
    else if vstar < e.2 then (e.1,vstar,e.2)
    else (e.1,e.2,vstar)
   have hh:∀e∈rc H X,x e∈(df C).filter (λt=>t.1=vstar\/t.2.1=vstar\/t.2.2=vstar):=by
    intro⟨u,w⟩ F;obtain⟨k,la,lb⟩:=J F;have W:u < w:=(J (d k)).2;have o:(u,w)∈C:=j k;have y:(u,vstar)∈C\/(vstar,u)∈C:=by
     rcases (J la).2 with h|h
     . exact yh (j h)
     . exact yi (j h)
    have z:(w,vstar)∈C\/(vstar,w)∈C:=by
     rcases (J lb).2 with h|h
     . exact yh (j h)
     . exact yi (j h)
    have h0:u≠vstar:=by
     rcases y with h|h
     . exact ((J (S h)).2).ne
     . exact ((J (S h)).2).ne.symm
    have h3:w≠vstar:=by
     rcases z with h|h
     . exact ((J (S h)).2).ne
     . exact ((J (S h)).2).ne.symm
    have r:∀a b,(a,b)∈C->a < b:=λa b h=>(J (S h)).2;dsimp only[x];split_ifs with g i
    . refine Q ⟨Q ⟨ya,g,W,?_,o,?_⟩,yh rfl⟩
      . exact y.resolve_left λh=>lt_asymm g (r _ _ h)
      . exact z.resolve_left λh=>lt_asymm (g.trans W) (r _ _ h)
    . have huv':u < vstar:=lt_of_le_of_ne (not_lt.mp g) h0;refine Q ⟨Q ⟨ya,huv',i,?_,?_,o⟩,yi (yh rfl)⟩
      . exact y.resolve_right λh=>lt_asymm huv' (r _ _ h)
      . exact z.resolve_left λh=>lt_asymm i (r _ _ h)
    . have hwv':w < vstar:=lt_of_le_of_ne (not_lt.mp i) h3;refine Q ⟨Q ⟨ya,W,hwv',o,?_,?_⟩,yi (yi rfl)⟩
      . exact z.resolve_right λh=>lt_asymm hwv' (r _ _ h)
      . exact y.resolve_right λh=>lt_asymm (W.trans hwv') (r _ _ h)
   have hs:Set.InjOn x ↑(rc H X):=by
    intro⟨h8,h9⟩ T ⟨ha,hd⟩ U p;have lf:h8 < h9:=(J (d (J T).1)).2;have lg:ha < hd:=(J (d (J U).1)).2;have l4:h8≠vstar:=by
     rcases (J (J T).2.1).2 with h|h
     . exact ((J (d h)).2).ne
     . exact ((J (d h)).2).ne.symm
    have l5:h9≠vstar:=by
     rcases (J (J T).2.2).2 with h|h
     . exact ((J (d h)).2).ne
     . exact ((J (d h)).2).ne.symm
    have l6:ha≠vstar:=by
     rcases (J (J U).2.1).2 with h|h
     . exact ((J (d h)).2).ne
     . exact ((J (d h)).2).ne.symm
    have l7:hd≠vstar:=by
     rcases (J (J U).2.2).2 with h|h
     . exact ((J (d h)).2).ne
     . exact ((J (d h)).2).ne.symm
    dsimp only[x] at p;split_ifs at p with a1 a2 b1 b2 c1 c2 <;> simp only[yx] at p <;> rcases p with ⟨r1,r2,r3⟩ <;> first | (subst r1;subst r2;rfl)|(subst r2;subst r3;rfl)|(subst r1;subst r3;rfl) | (exfalso;omega)
   exact (qy x hh hs).trans L
  have h5:#(rd H X B)+2*#(rc H B)=∑u∈B,re H u:=by
   unfold re;have ht:∑u∈B,#(H.filter λe=>e.1=u\/e.2=u)=∑u∈B,∑e∈H,if e.1=u\/e.2=u then 1 else 0:=wj rfl λu _=>by rw[j0,sum_filter]
   rw[ht,sum_comm];have P:H=rc H X∪rd H X B∪rc H B:=by
    ext e;simp only[rc,rd,wf,wa];constructor
    . intro k;have heV':=(J k).2;by_cases g:e.1∈X<;>by_cases i:e.2∈X
      . exact yh (yh ⟨k,g,i⟩)
      . exact yh (yi ⟨k,yh ⟨g,qb ⟨heV'.2,i⟩⟩⟩)
      . exact yh (yi ⟨k,yi ⟨qb ⟨heV'.1,g⟩,i⟩⟩)
      . exact yi ⟨k,qb ⟨heV'.1,g⟩,qb ⟨heV'.2,i⟩⟩
    . rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩)<;>exact h
   have f:Disjoint X B:=disjoint_sdiff_self_right;have hn:Disjoint (rc H X) (rd H X B):=by
    rw[qv];intro e g i;obtain⟨_,hf,hg⟩:=J g;rcases (J i).2 with ⟨_,V⟩|⟨V,_⟩
    . exact qv.mp f hg V
    . exact qv.mp f hf V
   have ho:Disjoint (rc H X∪rd H X B) (rc H B):=by
    rw[qv];intro e g i;obtain⟨_,m,q⟩:=J i;rcases qc g with c|hc
    . exact qv.mp f (J c).2.1 m
    . rcases (J hc).2 with ⟨c,_⟩|⟨_,c⟩
      . exact qv.mp f c m
      . exact qv.mp f c q
   have hw:∀e∈H,(∑u∈B,if e.1=u\/e.2=u then 1 else 0)=(if e∈rd H X B then 1 else 0)+(if e∈rc H B then 2 else 0):=by
    intro e k;have l8:e.1≠e.2:=((J (d k)).2).ne;have hi:#(B.filter λu=>e.1=u\/e.2=u)=(if e.1∈B then 1 else 0)+(if e.2∈B then 1 else 0):=by
     have p:B.filter (λu=>e.1=u\/e.2=u)=(if e.1∈B then {e.1} else ∅)∪(if e.2∈B then {e.2} else ∅):=by
      ext u;by_cases g:e.1∈B<;>by_cases i:e.2∈B <;> simp only[g,i,↓reduceIte,wa,wf,w6,w0,or_false,false_or]
      . exact⟨λh=>h.2.imp Eq.symm Eq.symm,λh=>by
         rcases h with rfl|rfl<;>simp[g,i]⟩
      . exact⟨λh=>h.2.elim Eq.symm (λh'=>yj (h' ▸ h.1) i),
         λh=>by subst h;exact⟨g,yh rfl⟩⟩
      . exact⟨λh=>h.2.elim (λh'=>yj (h' ▸ h.1) g) Eq.symm,
         λh=>by subst h;exact⟨i,yi rfl⟩⟩
      . exact⟨λh=>h.2.elim (λh'=>g (h' ▸ h.1)) (λh'=>i (h' ▸ h.1)),
         False.elim⟩
     rw[p,qs]
     . by_cases g:e.1∈B<;>by_cases i:e.2∈B<;>simp[g,i]
     . by_cases g:e.1∈B<;>by_cases i:e.2∈B<;>simp[g,i,l8]
    rw[←yt,hi];have heV':=(J k).2;by_cases g:e.1∈X<;>by_cases i:e.2∈X
    . have m:e.1∉B:=qv.mp f g;have q:e.2∉B:=qv.mp f i;simp[m,q,rd,rc,k]
    . have m:e.1∉B:=qv.mp f g;have q:e.2∈B:=qb ⟨heV'.2,i⟩;simp[m,q,rd,rc,k,g]
    . have m:e.1∈B:=qb ⟨heV'.1,g⟩;have q:e.2∉B:=qv.mp f i;simp[m,q,rd,rc,k,i]
    . have m:e.1∈B:=qb ⟨heV'.1,g⟩;have q:e.2∈B:=qb ⟨heV'.2,i⟩;simp[m,q,rd,rc,k,g,i]
   rw[wj rfl hw,ys];have s1:∑e∈H,(if e∈rd H X B then 1 else 0)=#(rd H X B):=by
    rw[←yt]
    congr 1;ext e;simp only[wa,rd];tauto
   have s2:∑e∈H,(if e∈rc H B then 2 else 0)=2*#(rc H B):=by
    rw[←sum_filter,qp,y7,z3]
    congr 2;ext e;simp only[wa,rc];tauto
   rw[s1,s2]
  have l2:#H=#(rc H X)+#(rd H X B)+#(rc H B):=by
   have f:Disjoint X B:=disjoint_sdiff_self_right;have P:H=rc H X∪rd H X B∪rc H B:=by
    ext e;simp only[rc,rd,wf,wa];constructor
    . intro k;have heV':=(J k).2;by_cases g:e.1∈X<;>by_cases i:e.2∈X
      . exact yh (yh ⟨k,g,i⟩)
      . exact yh (yi ⟨k,yh ⟨g,qb ⟨heV'.2,i⟩⟩⟩)
      . exact yh (yi ⟨k,yi ⟨qb ⟨heV'.1,g⟩,i⟩⟩)
      . exact yi ⟨k,qb ⟨heV'.1,g⟩,qb ⟨heV'.2,i⟩⟩
    . rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩)<;>exact h
   have hn:Disjoint (rc H X) (rd H X B):=by
    rw[qv];intro e g i;obtain⟨_,hf,hg⟩:=J g;rcases (J i).2 with ⟨_,V⟩|⟨V,_⟩
    . exact qv.mp f hg V
    . exact qv.mp f hf V
   have ho:Disjoint (rc H X∪rd H X B) (rc H B):=by
    rw[qv];intro e g i;obtain⟨_,m,q⟩:=J i;rcases qc g with c|hc
    . exact qv.mp f (J c).2.1 m
    . rcases (J hc).2 with ⟨c,_⟩|⟨_,c⟩
      . exact qv.mp f c m
      . exact qv.mp f c q
   conv_lhs=>rw[P]
   rw[qs ho,qs hn]
  have l3:#(rd H X B)+2*#(rc H B)<=n^2/4:=by
   rw[h5];have hj:#X=re H vstar:=rg d vstar;have Y:∑u∈B,re H u<=#B*#X:=by
    calc ∑u∈B,re H u<=∑_u∈B,re H vstar:=qm λu hu=>I u (qa hu).1
     _=#B*#X:=by rw[qp,y7,hj]
   have R:#B+#X<=n:=by have f:Disjoint X B:=disjoint_sdiff_self_right;rw[←qs f.symm];exact (zt _)
   have hk:#B*#X<=n^2/4:=by
    have h4:4*(#B*#X)<=n^2:=by zify at R ⊢;nlinarith only[R,kn ((#B : ℤ)- (#X : ℤ))]
    omega
   exact Y.trans hk
  have h6:rc C X=rc H X:=by
   ext e;simp only[rc,H,wa];constructor
   . rintro⟨o,g,i⟩;exact⟨⟨o,hX_sub_V' g,hX_sub_V' i⟩,g,i⟩
   . rintro⟨⟨o,_,_⟩,g,i⟩;exact⟨o,g,i⟩
  have l9:#(rc C Xᶜ)<=#(rc H B)+#B0*n:=by
   have hy:rc C Xᶜ \ rc H B⊆C\H:=by intro e F;obtain⟨g,i⟩:=qa F;obtain⟨o,lc,ld⟩:=J g;refine qb ⟨o,λk=>i ?_⟩;have heV':=(J k).2;exact Q ⟨k,qb ⟨heV'.1,qx.mp lc⟩,qb ⟨heV'.2,qx.mp ld⟩⟩
   have D:rc H B⊆rc C Xᶜ:=by intro e F;obtain⟨k,m,q⟩:=J F;exact Q ⟨j k,qx.mpr (qa m).2,qx.mpr (qa q).2⟩
   have E:=qk hy;rw[qu D,qu j] at E;have lh:=qk D;have li:=qk j;omega
  refine⟨X,hm,?_,?_⟩
  . change #C<=n^2/4+M+#B0*n;omega
  . change #(rc C X)+#(rc C Xᶜ)+#C <=
     n^2/4+2*M+2*#B0*n
    rw[h6];have hl:2*#B0*n=2*(#B0*n):=by ring
    omega
·
  have lj:#H=0:=by rw[jy,zf];intro e F;exact Z ⟨e.1,(J F).2.1⟩
  refine⟨∅,hm,?_,?_⟩
  . change #C<=n^2/4+M+#B0*n;omega
  . change #(rc C ∅)+#(rc C (∅ : l n)ᶜ)+#C <=
     n^2/4+2*M+2*#B0*n
    have g:#(rc C ∅)=0:=by simp[rc]
    have i:#(rc C (∅ : l n)ᶜ)<=#C:=qk (y9);have hl:2*#B0*n=2*(#B0*n):=by ring
    omega}
inductive _zS54|mk
lemma ri (n i D:ℕ) (hT:0 < i) (hD:0 < D):
 let M:=D*n^4/(12*i)+n^2/(2*D)
 ∃𝒞 : Finset (Finset (d8 n)),#𝒞<=(M+1)*(n^2)^M/\(∀C∈𝒞,C⊆d9 n/\#(df C)<=i+M*n)/\(∀G:Finset (d8 n),G⊆d9 n->df G=∅->∃C∈𝒞,G⊆C):=by{
classical
intro M;let o:dx n:=⟨d9 n,∅,∅,∅⟩;let q:Finset (Finset (d8 n)):=(O (d9 n)).filter λS=>#S<=M;let E (S:Finset (d8 n)):Finset (d8 n):=
 let d:=r5 i D S o
 d.A∪S
let 𝒞 : Finset (Finset (d8 n)):=
 (q.image E).filter λC=>C⊆d9 n/\#(df C)<=i+M*n
have T:#q<=(M+1)*(n^2)^M:=by
 rw[j0,←qz (g:=Finset.card) (t:=yp (M+1))
  (λS hS=>w7.mpr (z1 (J hS).2))]
 calc ∑k∈yp (M+1),∑_S∈q.filter (λS=>#S=k),1<=∑_k∈yp (M+1),(n^2)^M:=by
       apply qm;intro k hk;have l9:k<=M:=z2.mp (w7.mp hk);have hs:q.filter (λS=>#S=k)⊆(d9 n).powersetCard k:=by intro S hS;obtain⟨ld,le⟩:=J hS;exact w8.mpr ⟨q8 (J ld).1,le⟩
       rw[qp,y7,mul_one]
       calc #(q.filter (λS=>#S=k))<=#((d9 n).powersetCard k):=qk hs
        _=(#(d9 n)).choose k:=wp k (d9 n)
        _<=#(d9 n)^k:=by
         have hu:1<=k.factorial:=jq k;have hh:(#(d9 n)).choose k*k.factorial=(#(d9 n)).descFactorial k:=(Nat.mul_comm _ _).trans (zq _ _).symm
         calc (#(d9 n)).choose k<=(#(d9 n)).choose k*k.factorial:=zn _ hu
          _=(#(d9 n)).descFactorial k:=hh
          _<=#(d9 n)^k:=jb _ _
        _<=(n^2)^k:=y1 ((db n).trans (zc _ _)) k
        _<=(n^2)^M:=by
         by_cases la:n=0
         . subst la;have lb:M=0:=by simp[M]
           have lc:k=0:=by omega
           simp[lb,lc]
         . exact y0 (by positivity) l9
  _=(M+1)*(n^2)^M:=by rw[qp,wr,y7]
refine⟨𝒞,(qk (y9)).trans (j7.trans T),λC hC=>(J hC).2,?_⟩;intro G I l6;have hi:r6 i D G o:=by
 refine⟨j8 _,w1 _,w1 _,disjoint_empty_left _,disjoint_empty_left _,?_,λ_ h=>yj h (w0 _),λ_ h=>yj h (w0 _),λ_ h=>yj h (w0 _),λ_ h=>yj h (w0 _),λ_ _=>by simp[o,dv],by simp[o,dw],by simp[o],by simp[o]⟩
 simpa[o] using I
obtain⟨f,W,h4⟩:=r9 i D I l6 o hi;let d:=r5 i D G o;let S:=d.S₁∪d.S₂;have r:S⊆d9 n:=(wo f.S1_sub f.S2_sub).trans I;have hj:#(d.F)<=D*n^2:=by
 have hl:=f.F_loss;have hm:=r8 f.deg_le;have hn:#(d.A)<=#(d9 n):=qk f.A_sub;have hv:#(dw d.F d.A)<=#(d.F):=qk (y9);have h5:2*#(d9 n)<=n^2:=by have:=da n;omega
 calc #(d.F)=(#(d.F)- #(dw d.F d.A))+#(dw d.F d.A):=by omega
  _<=2*D*(#(d9 n)- #(d.A))+D*#(d.A):=z0 hl hm
  _<=2*D*(#(d9 n)- #(d.A))+2*D*#(d.A):=by nlinarith only
  _=2*D*#(d9 n):=by rw[←Nat.mul_add,ja hn]
  _=D*(2*#(d9 n)):=by ring
  _<=D*n^2:=wy D h5
have h6:d.S₁.card<=D*n^4/(12*i):=by
 have ho:=f.F_gain;have y:d.S₁.card*(12*i)<=D*n^4:=by
  calc d.S₁.card*(12*i)<=#(d.F)*n^2:=ho
   _<=(D*n^2)*n^2:=yd hj
   _=D*n^4:=by ring
 exact (zk (by omega)).mpr y
have h7:d.S₂.card<=n^2/(2*D):=by
 have hp:=f.S2_drop;have y:d.S₂.card*(2*D)<=n^2:=by
  have h5:2*#(d9 n)<=n^2:=by have:=da n;omega
  have Z:#(d9 n)- #(d.A)<=#(d9 n):=yz _ _
  calc d.S₂.card*(2*D)=2*(d.S₂.card*D):=by ring
   _<=2*(d.S₂.card*(D+1)):=by nlinarith only
   _<=2*(#(d9 n)- #(d.A)):=wy 2 hp
   _<=2*#(d9 n):=wy 2 Z
   _<=n^2:=h5
 exact (zk (by omega)).mpr y
have H:#S<=M:=(qr _ _).trans (z0 h6 h7);have U:E S=d.A∪S:=by unfold E;dsimp only;rw[h4]
have h8:E S⊆d9 n:=by rw[U];exact wo f.A_sub r
have h9:#(df (E S))<=i+M*n:=by
 rw[U];have hb:df (d.A∪S)⊆df d.A∪S.biUnion (λe=>(df (d9 n)).filter (dn e)):=by
  intro t ht;obtain⟨_,X,Y,y,V,h3⟩:=J ht;by_cases ha:(t.1,t.2.1)∈d.A/\(t.2.1,t.2.2)∈d.A/\(t.1,t.2.2)∈d.A
  . exact yb (Q ⟨ya,X,Y,ha.1,ha.2.1,ha.2.2⟩)
  . refine yc ?_
    have z:t∈df (d9 n):=Q ⟨ya,X,Y,Q ⟨ya,X⟩,Q ⟨ya,Y⟩,Q ⟨ya,X.trans Y⟩⟩;rcases qc y with lf|lg
    . rcases qc V with lh|li
      . rcases qc h3 with lj|lk
        . exact yj ⟨lf,lh,lj⟩ ha
        . exact qh ⟨(t.1,t.2.2),lk,
           Q ⟨z,yi (yi rfl)⟩⟩
      . exact qh ⟨(t.2.1,t.2.2),li,
         Q ⟨z,yi (yh rfl)⟩⟩
    . exact qh ⟨(t.1,t.2.1),lg,
       Q ⟨z,yh rfl⟩⟩
 have h0:∀e∈S,#((df (d9 n)).filter (dn e))<=n:=by
  intro e _;let j:Fin n × Fin n × Fin n->Fin n:=λt =>
   if e=(t.1,t.2.1) then t.2.2
   else if e=(t.2.1,t.2.2) then t.1
   else t.2.1
  have hw:Set.InjOn j ↑((df (d9 n)).filter (dn e)):=by
   intro a l7 b l8 ll;obtain⟨lm,ln⟩:=J l7;obtain⟨lo,lp⟩:=J l8;obtain⟨_,hc,hd,_,_,_⟩:=J lm;obtain⟨_,hf,hg,_,_,_⟩:=J lo;have R:∀t:Fin n × Fin n × Fin n,t.1 < t.2.1->t.2.1 < t.2.2->dn e t->({t.1,t.2.1,t.2.2}:l n)={e.1,e.2,j t}:=by
    intro⟨u,v,w⟩ hr lq he;have hy:(u,v)≠(v,w):=λh=>hr.ne (yk Prod.fst h);have hz:(u,v)≠(u,w):=λh=>lq.ne (yk Prod.snd h);have l0:(v,w)≠(u,w):=λh=>hr.ne.symm (yk Prod.fst h);rcases he with rfl|rfl|rfl
    . simp[j]
    . simp only[j,hy.symm,↓reduceIte];ext x;simp only[w5,w6];exact⟨λh=>by rcases h with rfl|rfl|rfl;exact yi (yi rfl);exact yh rfl;exact yi (yh rfl),λh=>by rcases h with rfl|rfl|rfl;exact yi (yh rfl);exact yi (yi rfl);exact yh rfl⟩
    . simp only[j,hz.symm,l0.symm,↓reduceIte];ext x;simp only[w5,w6];exact⟨λh=>by rcases h with rfl|rfl|rfl;exact yh rfl;exact yi (yi rfl);exact yi (yh rfl),λh=>by rcases h with rfl|rfl|rfl;exact yh rfl;exact yi (yi rfl);exact yi (yh rfl)⟩
   have m:({a.1,a.2.1,a.2.2}:l n)={b.1,b.2.1,b.2.2}:=by rw[R a hc hd ln,R b hf hg lp,ll]
   rcases a with ⟨c,K,p⟩;rcases b with ⟨L,N,P⟩
   dsimp only at hc hd hf hg m;have l1:c=L:=by
    have y:c∈({L,N,P}:l n):=m ▸ by simp
    have V:L∈({c,K,p}:l n):=m.symm ▸ by simp
    simp only[w5,w6] at y V;rcases y with rfl|rfl|rfl<;>rcases V with h|h|h<;>first | rfl|omega
   have l2:p=P:=by
    have y:p∈({L,N,P}:l n):=m ▸ by simp
    have V:P∈({c,K,p}:l n):=m.symm ▸ by simp
    simp only[w5,w6] at y V;rcases y with rfl|rfl|rfl<;>rcases V with h|h|h<;>first | rfl|omega
   subst l1;subst l2;have l3:K=N:=by
    have y:K∈({c,N,p}:l n):=m ▸ by simp
    simp only[w5,w6] at y;rcases y with h|h|h<;>first | exact h|omega
   subst l3;rfl
  calc #((df (d9 n)).filter (dn e))<=#(q2 n):=qy j (λ_ _=>ya) hw
   _=n:=by simp
 calc #(df (d.A∪S))<=#(df d.A∪S.biUnion (λe=>(df (d9 n)).filter (dn e))):=qk hb
  _<=#(df d.A)+#(S.biUnion (λe=>(df (d9 n)).filter (dn e))):=qr _ _
  _<=i+∑e∈S,#((df (d9 n)).filter (dn e)):=z0 W qq
  _<=i+∑_e∈S,n:=za (qm h0) i
  _=i+#S*n:=by rw[qp,y7]
  _<=i+M*n:=za (wx n H) i
refine⟨E S,Q ⟨qj ⟨S,Q ⟨q9 r,H⟩,rfl⟩,h8,h9⟩,?_⟩;rw[U];have l4:=f.cover_G;intro x hx
have:=l4 hx
simp only[S,wf] at this ⊢;tauto}
lemma rj (m r:ℕ) (n:1<=r) (x:r<=2^29): (∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k)<=4*2^(31*(m/r)):=by{
have w:=ky m r r 1 (by omega) n n;rw[one_pow,mul_one] at w;have j:(0:ℝ) < (r:ℝ):=by exact_mod_cast (by omega:0 < r)
have D:(((∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k):ℕ):ℝ)*(r:ℝ)^(m-m/r)<=((r:ℝ)+1)^m:=by exact_mod_cast w
have y:(((∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k):ℕ):ℝ)<=((1+(1:ℝ)/ (r:ℝ))^m)*(r:ℝ)^(m/r):=by
 have d:(0:ℝ) < (r:ℝ)^(m-m/r):=pow_pos j _;have z:((r:ℝ)+1)^m=((1+(1:ℝ)/ (r:ℝ))^m)*((r:ℝ)^m):=by rw[←mul_pow];congr 1;field_simp
 have f:(r:ℝ)^m=(r:ℝ)^(m/r)*(r:ℝ)^(m-m/r):=by rw[←yf,Nat.add_sub_of_le (zc m r)]
 have p:(((∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k):ℕ):ℝ)*(r:ℝ)^(m-m/r)<=(((1+(1:ℝ)/ (r:ℝ))^m)*(r:ℝ)^(m/r))*(r:ℝ)^(m-m/r):=by
  calc _<=((r:ℝ)+1)^m:=D
   _=((1+(1:ℝ)/ (r:ℝ))^m)*((r:ℝ)^(m/r)*(r:ℝ)^(m-m/r)):=by rw[z,f]
   _=_:=by ring
 exact zy p d
have c:(1+(1:ℝ)/ (r:ℝ))^m<=4*(2:ℝ)^(2*(m/r)):=by
 have o:m<=r*(m/r+1):=by
  have:=zm (a:=m) (b:=r) (by omega)
  nlinarith only[this]
 have e:(1:ℝ)<=1+(1:ℝ)/ (r:ℝ):=by
  linarith [show (0:ℝ)<=(1:ℝ)/ (r:ℝ) by positivity]
 have g:(1+(1:ℝ)/ (r:ℝ))^m<=(1+(1:ℝ)/ (r:ℝ))^(r*(m/r+1)):=pow_le_pow_right₀ e o;have i:(1+(1:ℝ)/ (r:ℝ))^r<=(4:ℝ):=by
  have q:(1+(1:ℝ)/ (r:ℝ))<=Real.exp ((1:ℝ)/ (r:ℝ)):=by linarith [Real.add_one_le_exp ((1:ℝ)/ (r:ℝ))]
  calc (1+(1:ℝ)/ (r:ℝ))^r<=(Real.exp ((1:ℝ)/ (r:ℝ)))^r:=pow_le_pow_left₀ (by positivity) q r
   _=Real.exp ((r:ℝ)*((1:ℝ)/ (r:ℝ))):=by rw[←Real.exp_nat_mul]
   _=Real.exp 1:=by congr 1;field_simp
   _<=4:=by linarith [Real.exp_one_lt_d9]
 calc (1+(1:ℝ)/ (r:ℝ))^m<=((1+(1:ℝ)/ (r:ℝ))^r)^(m/r+1):=by rw[←yg];exact g
  _<=(4:ℝ)^(m/r+1):=pow_le_pow_left₀ (by positivity) i _
  _=4*(2:ℝ)^(2*(m/r)):=by rw[pow_succ,yg];norm_num;ring
have t:(r:ℝ)^(m/r)<=(2:ℝ)^(29*(m/r)):=by
 have u:(r:ℝ)<=(2:ℝ)^29:=by exact_mod_cast x
 calc (r:ℝ)^(m/r)<=((2:ℝ)^29)^(m/r):=pow_le_pow_left₀ (by positivity) u _
  _=(2:ℝ)^(29*(m/r)):=by rw[←yg]
have v:(((∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k):ℕ):ℝ)<=((4*2^(31*(m/r)):ℕ):ℝ):=by
 calc (((∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k):ℕ):ℝ)<=((1+(1:ℝ)/ (r:ℝ))^m)*(r:ℝ)^(m/r):=y
  _<=(4*(2:ℝ)^(2*(m/r)))*(2:ℝ)^(29*(m/r)):=kb c t (by positivity) (by positivity)
  _=4*(2:ℝ)^(31*(m/r)):=by rw[z4,←yf];congr 2;omega
  _=((4*2^(31*(m/r)):ℕ):ℝ):=by push_cast;rfl
exact_mod_cast v}
lemma rk {α : Type*} [DecidableEq α] (E:Finset α) (r:ℕ) (m:1<=r) (e:r<=2^29): #((O E).filter λS=>#S<=#E/r)<=4*2^(31*(#E/r)):=by{
have f:#((O E).filter λS=>#S<=#E/r)=∑k∈(yp (#E+1)).filter (λk=>k<=#E/r),(#E).choose k:=by
 rw[j0,←qz (g:=Finset.card)
  (t:=(yp (#E+1)).filter λk=>k<=#E/r)]
 . apply wj rfl;intro k o;have d:k<=#E/r:=(J o).2;rw[qp,y7,mul_one,←wp]
   congr 1;ext S
   simp only[wa,wc,w8];exact⟨λ⟨⟨h1,_⟩,h3⟩=>⟨h1,h3⟩,λ⟨h1,h2⟩=>⟨⟨h1,h2 ▸ d⟩,h2⟩⟩
 . intro S q;obtain⟨i,j⟩:=J q;exact Q ⟨w7.mpr
    (z1 (qk (q8 i))),j⟩
rw[f];exact rj #E r m e}
lemma rl (K:ℕ):3^K*2^(K/3)<=4^K:=by{
have g:(3^3*2)^(K/3)<=(4^3)^(K/3):=y1 (by norm_num) (K/3);have d:3^(K % 3)<=4^(K % 3):=y1 (by norm_num) (K % 3);have e:=wz g d;have f:3*(K/3)+K % 3=K:=Nat.div_add_mod K 3
calc 3^K*2^(K/3)=3^(3*(K/3)+K % 3)*2^(K/3):=by rw[f]
 _=((3^3)^(K/3)*2^(K/3))*3^(K % 3):=by rw[yf,yg];ring
 _=(3^3*2)^(K/3)*3^(K % 3):=by rw[←mul_pow]
 _<=(4^3)^(K/3)*4^(K % 3):=e
 _=4^(3*(K/3)+K % 3):=by rw[yf,yg]
 _=4^K:=by rw[f]}
lemma rm (K c:ℕ) (z:0 < c): ∀ᶠ n:ℕ in atTop,2^(10*n)*n.factorial*(K*n*zh n+1)*(n^2)^(K*n*zh n)<=2^(n^2/c):=by{
have G:Tendsto (λn:ℕ=>Real.log (n:ℝ)/ ((n:ℝ)^((1:ℝ)/ 4))) atTop (nhds 0):=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
 tendsto_natCast_atTop_atTop
have x:∀ᶠ n:ℕ in atTop,Real.log (n:ℝ)/ ((n:ℝ)^((1:ℝ)/ 4)) < 1/(8*((K+4:ℕ):ℝ)*(c:ℝ)):=(tendsto_order.mp G).2 _ (by positivity);have H:∀ᶠ n:ℕ in atTop,(max (100*c*(K+4)) 1000)^4<=n:=jc _;filter_upwards [x,H] with n hn hnbig
have a:100<=n:=by have f:1000^4<=n:=ym (y1 (kq _ _) 4) hnbig;omega
have d:(0:ℝ) < (n:ℝ):=by positivity
have S:n.factorial<=n^n:=Nat.factorial_le_pow n;have W:K*n*zh n+1<=n^(K+2):=by
 have T:zh n<=n:=Nat.sqrt_le_self n;have f:K*n*zh n<=K*n^2:=by
  calc K*n*zh n<=K*n*n:=ye T
   _=K*n^2:=by ring
 have I:K*n^2+1<=(K+1)*n^2:=by nlinarith only[a]
 have U:K+1<=n^K:=by
  have : K+4<=n:=by have h':(100*c*(K+4))^4<=n:=ym (y1 (kp _ _) 4) hnbig;have h'':100*c*(K+4)<=(100*c*(K+4))^4:=jp (by omega) _;nlinarith only[h',h'',z]
  induction K with
  |zero=>simp
  |succ k _ =>
   calc k+1+1<=n:=by omega
    _<=n^(k+1):=jp (by omega) n
 calc K*n*zh n+1<=(K+1)*n^2:=by omega
  _<=n^K*n^2:=yd U
  _=n^(K+2):=by rw[←yf]
have r:2^(10*n)*n.factorial*(K*n*zh n+1)*(n^2)^(K*n*zh n)<=2^(10*n)*n^(n+(K+2)+2*(K*n*zh n)):=by
 have b:(n^2)^(K*n*zh n)=n^(2*(K*n*zh n)):=by rw[←yg]
 rw[b]
 calc 2^(10*n)*n.factorial*(K*n*zh n+1)*n^(2*(K*n*zh n))<=2^(10*n)*n^n*n^(K+2)*n^(2*(K*n*zh n)):=by gcongr
  _=2^(10*n)*n^(n+(K+2)+2*(K*n*zh n)):=by rw[yf,yf];ring
suffices p:((2^(10*n)*n^(n+(K+2)+2*(K*n*zh n)):ℕ):ℝ)<=((2^(n^2/c):ℕ):ℝ) by
 exact ym r (by exact_mod_cast p)
have y:Real.log (n:ℝ)<=((n:ℝ)^((1:ℝ)/ 4))/ (8*((K+4:ℕ):ℝ)*(c:ℝ)):=by
 have g:(0:ℝ) < (n:ℝ)^((1:ℝ)/ 4):=kf d _;exact (kk g).mp hn |>.le |> λh=>by
  calc Real.log (n:ℝ)<=1/(8*((K+4:ℕ):ℝ)*(c:ℝ))*(n:ℝ)^((1:ℝ)/ 4):=h
   _=(n:ℝ)^((1:ℝ)/ 4)/ (8*((K+4:ℕ):ℝ)*(c:ℝ)):=by ring
have i:(zh n:ℝ)<=(n:ℝ)^((1:ℝ)/ 2):=by rw[←zr];exact Real.le_sqrt_of_sq_le (by rw[sq];exact_mod_cast Nat.sqrt_le n)
have e:(n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 4)<=(n:ℝ)^((3:ℝ)/ 4):=by rw[←jd d];norm_num
have t:(n:ℝ)^((3:ℝ)/ 4)<=(n:ℝ):=by
 have f:(1:ℝ)<=(n:ℝ):=by exact_mod_cast (by omega:1<=n)
 calc (n:ℝ)^((3:ℝ)/ 4)<=(n:ℝ)^(1:ℝ):=zs f (by norm_num)
  _=(n:ℝ):=Real.rpow_one _
have D:((n+(K+2)+2*(K*n*zh n):ℕ):ℝ)<=2*((K+4:ℕ):ℝ)*(n:ℝ)*(n:ℝ)^((1:ℝ)/ 2):=by
 push_cast;have f:(1:ℝ)<=(n:ℝ)^((1:ℝ)/ 2):=ke (by exact_mod_cast (by omega:1<=n)) (by norm_num);have I:(K:ℝ)+2<=(n:ℝ):=by have h':(100*c*(K+4))^4<=n:=ym (y1 (kp _ _) 4) hnbig;have h'':100*c*(K+4)<=(100*c*(K+4))^4:=jp (by omega) _;exact_mod_cast (by nlinarith only[h',h'',z]:K+2<=n)
 have N:(K:ℝ)*(n:ℝ)*(zh n:ℝ)<=(K:ℝ)*(n:ℝ)*(n:ℝ)^((1:ℝ)/ 2):=jf i (by positivity);nlinarith only[f,I,N,d]
have E:((n+(K+2)+2*(K*n*zh n):ℕ):ℝ)*Real.log (n:ℝ)<=(n:ℝ)^2/(4*(c:ℝ)):=by
 have u:0<=Real.log (n:ℝ):=kd (by exact_mod_cast (by omega:1<=n));have M:(0:ℝ) < ((K+4:ℕ):ℝ)*(c:ℝ):=by positivity
 calc ((n+(K+2)+2*(K*n*zh n):ℕ):ℝ)*Real.log (n:ℝ)<=(2*((K+4:ℕ):ℝ)*(n:ℝ)*(n:ℝ)^((1:ℝ)/ 2))*((n:ℝ)^((1:ℝ)/ 4)/ (8*((K+4:ℕ):ℝ)*(c:ℝ))):=kb D y u (by positivity)
  _=(n:ℝ)*((n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 4))/ (4*(c:ℝ)):=by
   field_simp;ring
  _<=(n:ℝ)*(n:ℝ)/ (4*(c:ℝ)):=by gcongr;exact e.trans t
  _=(n:ℝ)^2/(4*(c:ℝ)):=by ring
have F:(1:ℝ)/ 2 < Real.log 2:=by
 have:=Real.log_two_gt_d9
 linarith
have v:(n:ℝ)^2/(4*(c:ℝ))<=((n^2/c:ℕ):ℝ)*Real.log 2-(10*(n:ℝ))*Real.log 2:=by
 have P:(n:ℝ)^2/(c:ℝ)- 1<=((n^2/c:ℕ):ℝ):=by
  have f:n^2 < n^2/c*c+c:=zm z;have I:(n:ℝ)^2<=((n^2/c:ℕ):ℝ)*(c:ℝ)+(c:ℝ):=by
   have : (n^2:ℝ)<=(((n^2/c*c+c:ℕ)):ℝ):=by exact_mod_cast f.le
   push_cast at this;linarith
  rw[kl];rw[kj (by positivity:(0:ℝ) < (c:ℝ))];linarith
 have w:100*c<=n:=by have h':(100*c*(K+4))^4<=n:=ym (y1 (kp _ _) 4) hnbig;have h'':100*c*(K+4)<=(100*c*(K+4))^4:=jp (by omega) _;nlinarith only[h',h'']
 have j:100*(c:ℝ)<=(n:ℝ):=by exact_mod_cast w
 have R:10*(n:ℝ)+1<=(n:ℝ)^2/(4*(c:ℝ)):=by
  rw[le_div_iff₀ (by positivity:(0:ℝ) < 4*(c:ℝ))];have : (1:ℝ)<=(c:ℝ):=by exact_mod_cast z
  nlinarith only[j,this]
 have q:(3:ℝ)/ 4*((n:ℝ)^2/(c:ℝ))<=((n^2/c:ℕ):ℝ)- 10*(n:ℝ):=by
  have Y:(n:ℝ)^2/(4*(c:ℝ))=(1:ℝ)/ 4*((n:ℝ)^2/(c:ℝ)):=by ring
  linarith
 have m:(0:ℝ)<=((n^2/c:ℕ):ℝ)- 10*(n:ℝ):=ym (by positivity:(0:ℝ)<=(3:ℝ)/ 4*((n:ℝ)^2/(c:ℝ))) q;have V:(3:ℝ)/ 4*((n:ℝ)^2/(c:ℝ))*((1:ℝ)/ 2)<=(((n^2/c:ℕ):ℝ)- 10*(n:ℝ))*Real.log 2:=kb q F.le (by norm_num) m;have X:(n:ℝ)^2/(4*(c:ℝ))<=(3:ℝ)/ 4*((n:ℝ)^2/(c:ℝ))*((1:ℝ)/ 2):=by
  have : (0:ℝ)<=(n:ℝ)^2/(c:ℝ):=by positivity
  linarith [show (n:ℝ)^2/(4*(c:ℝ))=(1:ℝ)/ 4*((n:ℝ)^2/(c:ℝ)) by ring]
 linarith
have o:Real.log ((2^(10*n)*n^(n+(K+2)+2*(K*n*zh n)):ℕ):ℝ)<=Real.log ((2^(n^2/c):ℕ):ℝ):=by
 push_cast;rw[Real.log_mul (by positivity) (by positivity),jr,jr,jr];have L:((10*n:ℕ):ℝ)=10*(n:ℝ):=by push_cast;ring
 rw[L];linarith [E,v]
exact (Real.log_le_log_iff (by positivity) (by positivity)).mp o}
def rn {n:ℕ} (u v:Fin n):d8 n:=if u < v then (u,v) else (v,u)
lemma ro {n:ℕ} {u v:Fin n} (h:u≠v): rn u v∈d9 n:=by{
simp only[d9,wa,qw,z5,rn];split_ifs with hlt
. exact hlt
. exact lt_of_le_of_ne (not_lt.mp hlt) h.symm}
lemma rp {n:ℕ} {P:Rel n} {u v:Fin n} (h:u≠v): rn u v∈dd P<->dc P u v\/dc P v u:=by{
classical
simp only[dd,wa];constructor
. rintro⟨_,d⟩
  simp only[rn] at d;split_ifs at d<;>tauto
. intro d;refine⟨ro h,?_⟩;simp only[rn];split_ifs<;>tauto}
lemma rq {n:ℕ} {d e f g:Fin n} : rn d e=rn f g->(d=f/\e=g)\/(d=g/\e=f):=by
 simp only[rn];split_ifs<;>simp only[yx]<;>tauto
lemma rr {n:ℕ} {A B:l n} (d:Disjoint A B) {a b:Fin n} (e:a∈A) (f:b∈B): rn a b∈rd (d9 n) A B:=by{
have g:a≠b:=λh=>qv.mp d e (h ▸ f);simp only[rd,wa];refine⟨ro g,?_⟩;simp only[rn];split_ifs
. exact yh ⟨e,f⟩
. exact yi ⟨f,e⟩}
lemma rt {n:ℕ} {A B:l n} (d:Disjoint A B): #(rd (d9 n) A B)=#A*#B:=by{
have i:rd (d9 n) A B=(A×ˢB).image (λp=>rn p.1 p.2):=by
 ext e;simp only[rd,d9,wa,qw,z5,wh,wb];constructor
 . rintro⟨hlt,⟨h1,h2⟩|⟨h1,h2⟩⟩
   . refine⟨(e.1,e.2),⟨h1,h2⟩,?_⟩;simp[rn,hlt]
   . refine⟨(e.2,e.1),⟨h2,h1⟩,?_⟩;simp[rn,not_lt.mpr hlt.le]
 . rintro⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
   have m:a≠b:=λh=>qv.mp d ha (h ▸ hb);simp only[rn];split_ifs with hlt
   . exact⟨hlt,yh ⟨ha,hb⟩⟩
   . exact⟨lt_of_le_of_ne (not_lt.mp hlt) m.symm,yi ⟨hb,ha⟩⟩
rw[i,w9,qn];intro⟨t,u⟩ j ⟨v,w⟩ k o;obtain⟨f,q⟩:=q6 j;obtain⟨r,g⟩:=q6 k;rcases rq o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
. rfl
. exact yj f (zp.mp d g)}
lemma ru {n:ℕ} (C:Finset (d8 n)) (X:l n): #C=#(rc C X)+#(rc C Xᶜ)+#(rd C X Xᶜ):=by{
have d:C=rc C X∪rc C Xᶜ∪rd C X Xᶜ:=by ext e;simp only[rc,rd,wf,wa,qx];by_cases f:e.1∈X<;>by_cases g:e.2∈X<;>tauto
have k:Disjoint (rc C X) (rc C Xᶜ):=by rw[qv];intro e f g;exact (qx.mp (J g).2.1) (J f).2.1
have m:Disjoint (rc C X∪rc C Xᶜ) (rd C X Xᶜ):=by
 rw[qv];intro e f g;rcases (J g).2 with ⟨i,j⟩|⟨j,i⟩
 . rcases qc f with h|h
   . exact (qx.mp j) (J h).2.2
   . exact (qx.mp (J h).2.1) i
 . rcases qc f with h|h
   . exact (qx.mp j) (J h).2.1
   . exact (qx.mp (J h).2.2) i
conv_lhs=>rw[d]
rw[qs m,qs k]}
lemma rv {α : Type*} [DecidableEq α] (E:Finset α) (P:Finset (α × α)) (u:∀p∈P,p.1∈E/\p.2∈E/\p.1≠p.2) (k:∀p∈P,∀q∈P,p≠q->p.1≠q.1/\p.1≠q.2/\p.2≠q.1/\p.2≠q.2): #((O E).filter λS=>∀p∈P,¬(p.1∈S/\p.2∈S))<=3^#P*2^(#E-2*#P):=by
 induction P using Finset.induction_on generalizing E with
 |empty =>
  simp[card_powerset]
 |@insert p P' hp_not ih =>
  have y:=u p (j6 p P');let E':=(E.erase p.1).erase p.2;have V:#E'+2=#E:=by have T:p.2∈E.erase p.1:=w4.mpr ⟨y.2.2.symm,y.2.1⟩;have W:=j1 T;have h3:=j1 y.1;dsimp only[E'];omega
  have z:∀q∈P',q.1∈E'/\q.2∈E'/\q.1≠q.2:=by intro q G;have n:=u q (j2 G);have X:p≠q:=λh=>hp_not (h ▸ G);have H:=k p (j6 p P') q (j2 G) X;exact⟨w4.mpr ⟨H.2.2.1.symm,w4.mpr ⟨H.1.symm,n.1⟩⟩,w4.mpr ⟨H.2.2.2.symm,w4.mpr ⟨H.2.1.symm,n.2.1⟩⟩,n.2.2⟩
  have v:∀q₁∈P',∀q₂∈P',q₁≠q₂->q₁.1≠q₂.1/\q₁.1≠q₂.2/\q₁.2≠q₂.1/\q₁.2≠q₂.2:=λq₁ r q₂ t=>k q₁ (j2 r) q₂ (j2 t);have Y:=ih E' z v;let i:=(O E).filter λS=>∀q∈insert p P',¬(q.1∈S/\q.2∈S);let Good':=(O E').filter λS=>∀q∈P',¬(q.1∈S/\q.2∈S);let I:Finset α->Fin 3 × Finset α:=λS =>
   let Z:Fin 3:=if p.1∈S then ⟨1,by omega⟩ else if p.2∈S then ⟨2,by omega⟩ else ⟨0,by omega⟩
   (Z,(S.erase p.1).erase p.2)
  have K:∀S∈i,I S∈(yo:Finset (Fin 3))×ˢGood':=by
   intro S hS;obtain⟨h0,M⟩:=J hS;have hSE':(S.erase p.1).erase p.2⊆E':=by intro x hx;have a:=w4.mp hx;have b:=w4.mp a.2;exact w4.mpr ⟨a.1,w4.mpr ⟨b.1,q8 h0 b.2⟩⟩
   refine q7 ⟨ya,Q ⟨q9 hSE',?_⟩⟩;intro q G ⟨T,W⟩;exact M q (j2 G)
    ⟨mem_of_mem_erase (mem_of_mem_erase T),mem_of_mem_erase (mem_of_mem_erase W)⟩
  have U:Set.InjOn I ↑i:=by
   intro f r e t R;have h4:=(J r).2 p (j6 p P');have h5:=(J t).2 p (j6 p P');simp only[I,yx] at R;obtain⟨g,N⟩:=R;have j:p.1∈f<->p.1∈e:=by
    by_cases a:p.1∈f<;>by_cases b:p.1∈e
    . exact⟨λ_=>b,λ_=>a⟩
    . simp only[a,b,↓reduceIte] at g;by_cases d:p.2∈e<;>simp only[d,↓reduceIte,yy] at g<;>omega
    . simp only[a,b,↓reduceIte] at g;by_cases c:p.2∈f<;>simp only[c,↓reduceIte,yy] at g<;>omega
    . exact⟨λh=>yj h a,λh=>yj h b⟩
   have L:p.2∈f<->p.2∈e:=by
    by_cases a:p.1∈f
    . have b:p.1∈e:=j.mp a;exact⟨λh=>yj ⟨a,h⟩ h4,λh=>yj ⟨b,h⟩ h5⟩
    . have b:p.1∉e:=λh=>a (j.mpr h);by_cases c:p.2∈f<;>by_cases d:p.2∈e
      . exact⟨λ_=>d,λ_=>c⟩
      . simp only[a,b,c,d,↓reduceIte,yy] at g;omega
      . simp only[a,b,c,d,↓reduceIte,yy] at g;omega
      . exact⟨λh=>yj h c,λh=>yj h d⟩
   ext x;by_cases D:x=p.1
   . subst D;exact j
   . by_cases F:x=p.2
     . subst F;exact L
     . have m:=yw.mp N x;simp only[w4] at m;exact⟨λh=>(m.mp ⟨F,D,h⟩).2.2,λh=>(m.mpr ⟨F,D,h⟩).2.2⟩
  have o:#i<=3*#Good':=by
   calc #i<=#((yo:Finset (Fin 3))×ˢGood'):=qy I K U
    _=3*#Good':=by simp[card_product]
  rw[zd hp_not];have w:#E-2*(#P'+1)=#E' - 2*#P':=by omega
  rw[w,pow_succ']
  calc #i<=3*#Good':=o
   _<=3*(3^#P'*2^(#E' - 2*#P')):=wy 3 Y
   _=3*3^#P'*2^(#E' - 2*#P'):=by ring
lemma rx {α : Type*} [DecidableEq α] (E:Finset α) (P:Finset (α × α)) [DecidablePred λS:Finset α=>∀p∈P,¬(p.1∈S/\p.2∈S)] (e:∀p∈P,p.1∈E/\p.2∈E/\p.1≠p.2) (d:∀p∈P,∀q∈P,p≠q->p.1≠q.1/\p.1≠q.2/\p.2≠q.1/\p.2≠q.2): #((O E).filter λS=>∀p∈P,¬(p.1∈S/\p.2∈S))<=3^#P*2^(#E-2*#P):=by
 convert rv E P e d using 2
 ext S;simp
def ry {n:ℕ} (R:Fin n->Fin n->Prop) (U:l n) (M:q0 n):Prop:=(∀p∈M,p.1∈U/\p.2∈U/\p.1≠p.2/\R p.1 p.2)/\(∀p∈M,∀q∈M,p≠q->p.1≠q.1/\p.1≠q.2/\p.2≠q.1/\p.2≠q.2)
lemma rz {n:ℕ} (R:Fin n->Fin n->Prop) (U:l n): ∃M:q0 n,ry R U M/\
 let V:=M.biUnion λp=>({p.1,p.2}:l n)
 V⊆U/\#V<=2*#M/\
 ∀u∈U\V,∀v∈U\V,u≠v->¬R u v:=by{
classical
let g:Finset (q0 n):=
 (O (U×ˢU)).filter λM=>ry R U M
have b:g.Nonempty:=by refine⟨∅,Q ⟨q9 (w1 _),?_⟩⟩;exact⟨λ_ h=>yj h (w0 _),λ_ h=>yj h (w0 _)⟩
obtain⟨M,r,t⟩:=je g Finset.card b;have j:=(J r).2;let V:l n:=M.biUnion λp=>{p.1,p.2};refine⟨M,j,?_,?_,?_⟩
. intro x G;obtain⟨p,d,y⟩:=qg G;simp only[w5,w6] at y;rcases y with rfl|rfl
  . exact (j.1 p d).1
  . exact (j.1 p d).2.1
. calc #V<=∑p∈M,#({p.1,p.2}:l n):=qq
   _<=∑_p∈M,2:=qm λp _=>card_le_two
   _=2*#M:=by rw[qp,y7,z3]
. intro u H v I D a;obtain⟨E,e⟩:=qa H;obtain⟨F,i⟩:=qa I;have o:(u,v)∉M:=λh=>e (qh ⟨(u,v),h,by simp⟩)
  have hM':ry R U (insert (u,v) M):=by
   refine⟨?_,?_⟩
   . intro p m;rcases w5.mp m with rfl|d
     . exact⟨E,F,D,a⟩
     . exact j.1 p d
   . intro p m q K z;rcases w5.mp m with rfl|d <;>
     rcases w5.mp K with rfl|f
     . exact yj rfl z
     . refine⟨λh=>e (qh ⟨q,f,by dsimp only at h;simp[h]⟩),
        λh=>e (qh ⟨q,f,by dsimp only at h;simp[h]⟩),
        λh=>i (qh ⟨q,f,by dsimp only at h;simp[h]⟩),
        λh=>i (qh ⟨q,f,by dsimp only at h;simp[h]⟩)⟩
     . refine⟨λh=>e (qh ⟨p,d,by dsimp only at h;simp[h]⟩),
        λh=>i (qh ⟨p,d,by dsimp only at h;simp[h]⟩),
        λh=>e (qh ⟨p,d,by dsimp only at h;simp[h]⟩),
        λh=>i (qh ⟨p,d,by dsimp only at h;simp[h]⟩)⟩
     . exact j.2 p d q f z
  have k:insert (u,v) M∈g:=by refine Q ⟨q9 ?_,hM'⟩;intro p m;have w:=hM'.1 p m;exact q7 ⟨w.1,w.2.1⟩
  have c:=t (insert (u,v) M) k;rw[zd o] at c;omega}
def v0 {n:ℕ} (C:Finset (d8 n)) (X:l n):Prop:=C⊆d9 n/\#(rc C X)+#(rc C Xᶜ)<=2*(n^2/10^19)+4/\499*n/1000<=#X/\#X<=n-499*n/1000
open Classical in
lemma v1 : ∀ᶠ n:ℕ in atTop,∃𝒢 : Finset (Finset (d8 n)× l n),#𝒢<=2^(n^2/10^25)/\(∀p∈𝒢,v0 p.1 p.2)/\#((q1 n).filter λP =>
 q4 P/\¬∃p∈𝒢,dd P⊆p.1)<=
 2^(n^2/4-n^2/(2*10^19)):=by{
classical
have l1:=rm (10^41) (10^25) (by positivity);have hh:∀ᶠ n:ℕ in atTop,10^170<=n:=jc _;filter_upwards [l1,hh] with n hnov hnbig
let d:ℕ:=n^3/10^41;let D:ℕ:=zh n;have c:10^85<=D:=by
 rw[Nat.le_sqrt]
 calc 10^85*10^85=10^170:=by norm_num
  _<=n:=hnbig
have k:10^45<=n:=ym (by norm_num) hnbig;clear hnbig;have E:0 < d:=by have : 10^41<=n^3:=ym (by norm_num) (ym k (jp (by omega) n));exact k9 this (by norm_num)
have u:0 < D:=Nat.sqrt_pos.mpr (by omega);obtain⟨𝒞,h𝒞_card,h𝒞_spec,h𝒞_cov⟩:=ri n d D E u;let e:ℕ:=D*n^4/(12*d)+n^2/(2*D);have m:e<=10^41*n*zh n:=by
 have hi:n^3<=2*(10^41*d):=by have i:n^3 < d*10^41+10^41:=zx;linarith only[i,E]
 have T:D*n^4/(12*d)<=10^41*n*D/2:=by
  rw[Nat.div_le_iff_le_mul_add_pred (by omega)];have a:D*n^4=D*n*n^3:=by ring
  have hj:10^41*n*D<=2*(10^41*n*D/2)+1:=by omega
  have K:1<=D*n:=k8 u (by omega);rw[a];have h6:6*d*(10^41*n*D)<=12*d*(10^41*n*D/2)+6*d:=by nlinarith only[hj]
  have h3:3*(D*n*n^3)<=6*d*(10^41*n*D):=by nlinarith only[hi,K]
  omega
 have U:n^2/(2*D)<=n*D:=by
  have l3:n < (D+1)*(D+1):=Nat.lt_succ_sqrt n;have hD2':n<=2*D^2:=by nlinarith only[l3,c]
  rw[Nat.div_le_iff_le_mul_add_pred (by omega)];nlinarith only[hD2',u]
 have hl:10^41*n*D/2+n*D<=10^41*n*D:=by
  have : 2*(n*D)<=10^41*n*D:=by linarith only[show 0<=n*D from zo _]
  omega
 exact (z0 T U).trans hl
have j:e*n<=d:=by
 have l4:D*D<=n:=Nat.sqrt_le n;have i:e*n<=10^41*n^2*D:=by
  calc e*n<=(10^41*n*D)*n:=wx n m
   _=10^41*n^2*D:=by ring
 have b:10^85*D<=n:=by
  calc 10^85*D<=D*D:=wx D c
   _<=n:=l4
 have h4:(e*n)*10^44<=n^3:=by
  calc (e*n)*10^44<=(10^41*n^2*D)*10^44:=yd i
   _=n^2*(10^85*D):=by ring
   _<=n^2*n:=ye b
   _=n^3:=by ring
 have h5:(e*n)*10^41<=n^3:=ym (ye (by norm_num)) h4;exact (zv).mpr h5
have h𝒞_fac_le : #𝒞*n.factorial<=2^(n^2/10^25):=by
 have y:(e+1)*(n^2)^e <=(10^41*n*zh n+1)*(n^2)^(10^41*n*zh n):=wz (k7 m) (y0 (by positivity) m);have i:#𝒞*n.factorial <=2^(10*n)*n.factorial*(10^41*n*zh n+1)*(n^2)^(10^41*n*zh n):=by
  have lh:1<=2^(10*n):=k6 _ _ (by omega)
  calc #𝒞*n.factorial<=(e+1)*(n^2)^e*n.factorial:=yd h𝒞_card
   _<=(10^41*n*zh n+1)*(n^2)^(10^41*n*zh n)*n.factorial:=yd y
   _<=2^(10*n)*((10^41*n*zh n+1)*(n^2)^(10^41*n*zh n)*n.factorial):=Nat.le_mul_of_pos_left _ (by positivity)
   _=_:=by ring
 exact i.trans hnov
let 𝒞_large:=𝒞.filter λC=>n^2/4-n^2/10^19<=#C;let 𝒞_small:=𝒞.filter λC=>#C < n^2/4-n^2/10^19;let g:ℕ:=n^2/10^20;have r:0 < g:=by have : 10^20<=n^2:=ym (by norm_num) (ym k (jp (by omega) n));exact k9 this (by norm_num)
have o:∀C∈𝒞_large,∃X:l n,v0 C X:=by
 intro C S;obtain⟨hd,lj⟩:=J S;obtain⟨q,Z⟩:=h𝒞_spec C hd;obtain⟨X,lg,_,hu⟩:=rh q g r;let b0:=#((q2 n).filter λv=>g < ra C v);have L:#(df C)<=2*d:=by
  calc #(df C)<=d+e*n:=Z
   _<=d+d:=za j d
   _=2*d:=by ring
 have l5:b0*n<=2*(n^2/10^20):=by
  have h0:n^2<=2*(10^20*g):=by have i:n^2 < g*10^20+10^20:=zx;linarith only[i,r]
  have i:b0*n^2<=12*10^20*d:=by
   calc b0*n^2<=b0*(2*(10^20*g)):=wy b0 h0
    _=2*10^20*(b0*g):=by ring
    _<=2*10^20*(3*#(df C)):=ye lg
    _<=2*10^20*(3*(2*d)):=ye (wy 3 L)
    _=12*10^20*d:=by ring
  have ho:d*10^41<=n^3:=y2 _ _;have b:(b0*n)*n*10^41<=12*10^20*n^3:=by
   calc (b0*n)*n*10^41=(b0*n^2)*10^41:=by ring
    _<=(12*10^20*d)*10^41:=yd i
    _=12*10^20*(d*10^41):=by ring
    _<=12*10^20*n^3:=ye ho
  have h3:(b0*n)*10^21<=12*n^2:=by
   have a:(b0*n*10^21)*(n*10^20)<=(12*n^2)*(n*10^20):=by
    calc (b0*n*10^21)*(n*10^20)=(b0*n)*n*10^41:=by ring
     _<=12*10^20*n^3:=b
     _=(12*n^2)*(n*10^20):=by ring
   have hr:0 < n*10^20:=k8 (lt_of_lt_of_le (by norm_num) k) (by norm_num);exact y3 a hr
  have h4:n^2 < n^2/10^20*10^20+10^20:=zx;have h5:10^20<=n^2/10^20:=by have : 10^40<=n^2:=ym (by norm_num) (ym k (jp (by omega) n));exact (zv).mpr this
  have h6:12*n^2<=2*(n^2/10^20)*10^21:=by
   have h7:10^20<=n^2/10^20*10^19:=by
    calc 10^20<=10^20*10^19:=by norm_num
     _<=n^2/10^20*10^19:=yd h5
   calc 12*n^2<=12*(n^2/10^20*10^20+10^20):=wy 12 h4.le
    _<=12*(n^2/10^20*10^20+n^2/10^20*10^19):=wy 12 (za h7 _)
    _=132*10^19*(n^2/10^20):=by ring
    _<=200*10^19*(n^2/10^20):=yd (by norm_num)
    _=2*(n^2/10^20)*10^21:=by ring
  exact y3 (h3.trans h6) (by norm_num)
 have li:2*g+2*b0*n<=n^2/10^19:=by
  have i:2*b0*n=2*(b0*n):=by ring
  have b:6*(n^2/10^20)<=n^2/10^19:=by
   have hs:(n^2/10^20)*10^20<=n^2:=y2 _ _;have ht:6*(n^2/10^20)*10^19<=n^2:=by nlinarith only[hs]
   exact (zv).mpr ht
  dsimp only[g];omega
 have M:#(rc C X)+#(rc C Xᶜ)<=2*(n^2/10^19)+4:=by have hfur':#(rc C X)+#(rc C Xᶜ)+#C <=n^2/4+2*g+2*b0*n:=hu;omega
 have z:499*n/1000<=#X/\#X<=n-499*n/1000:=by
  have he:#(rd C X Xᶜ)<=#X*(n-#X):=by
   have hv:rd C X Xᶜ⊆rd (d9 n) X Xᶜ :=filter_subset_filter _ q;have F:=rt (A:=X) (B:=Xᶜ) k5;have V:#Xᶜ=n-#X:=by rw[jl,wt]
   rw[V] at F;exact (qk hv).trans F.le
  have l0:=ru C X;have hw:#X<=n:=(zt X);have hx:n^2/4-3*(n^2/10^19)- 4<=#X*(n-#X):=by omega
  have W:(2*(#X : ℤ)- (n : ℤ))^2<=12*((n^2/10^19:ℕ):ℤ)+20:=by
   have h8:n^2 < n^2/4*4+4:=zx;have i:(n : ℤ)^2<=4*((n^2/4:ℕ):ℤ)+3:=by
    have : (n : ℤ)^2 < ((n^2/4:ℕ):ℤ)*4+4:=by exact_mod_cast h8
    linarith only[this]
   have b:((n^2/4:ℕ):ℤ)- 3*((n^2/10^19:ℕ):ℤ)- 4 <=(#X : ℤ)*((n : ℤ)- (#X : ℤ)):=by
    have h9:n^2/4<=#X*(n-#X)+3*(n^2/10^19)+4:=by omega
    have hf:((n^2/4:ℕ):ℤ)<=((#X*(n-#X):ℕ):ℤ)+3*((n^2/10^19:ℕ):ℤ)+4:=by exact_mod_cast h9
    rw[Nat.cast_mul,Nat.cast_sub hw] at hf;linarith only[hf]
   nlinarith only[i,b]
  have N:((n^2/10^19:ℕ):ℤ)*10^19<=(n : ℤ)^2:=by exact_mod_cast y2 (n^2) (10^19)
  have hy:(10^10 : ℤ)<=(n : ℤ):=by exact_mod_cast (ym (by norm_num:10^10<=10^45) k)
  have Y:(2*(#X : ℤ)- (n : ℤ))^2<=((n : ℤ)/ 1000)^2:=by
   have hq:(n : ℤ)<=1000*((n : ℤ)/ 1000)+999:=by omega
   nlinarith only[W,N,hy,hq]
  have ll : -((n : ℤ)/ 1000)<=2*(#X : ℤ)- (n : ℤ)/\2*(#X : ℤ)- (n : ℤ)<=(n : ℤ)/ 1000:=by
   have l6:(0 : ℤ)<=(n : ℤ)/ 1000:=by omega
   constructor<;>nlinarith only[Y,l6]
  have l7:499*n/1000<=#X:=by
   have : 499*(n : ℤ)<=1000*(#X : ℤ):=by omega
   have : 499*n<=1000*#X:=by exact_mod_cast this
   omega
  have l8:#X<=n-499*n/1000:=by
   have : 1000*(#X : ℤ)<=501*(n : ℤ):=by omega
   have : 1000*#X<=501*n:=by exact_mod_cast this
   omega
  exact⟨l7,l8⟩
 exact⟨X,q,M,z.1,z.2⟩
let f:Finset (d8 n)->Finset (d8 n)× l n:=λC =>
 if h:C∈𝒞_large then (C,Classical.choose (o C h)) else (C,∅)
let 𝒢 : Finset (Finset (d8 n)× l n):=𝒞_large.image f;refine⟨𝒢,?_,?_,?_⟩
. calc #𝒢<=#𝒞_large:=j7
   _<=#𝒞:=qk (y9)
   _<=#𝒞*n.factorial:=zn _ (jq n)
   _<=2^(n^2/10^25):=h𝒞_fac_le
. intro p hp;obtain⟨C,S,rfl⟩:=qi hp;simp only[f,dif_pos S];exact zg (o C S)
·
  let G:=(q1 n).filter λP =>
   q4 P/\¬∃p∈𝒢,dd P⊆p.1
  have w:G⊆𝒞_small.biUnion (λC =>
   (q1 n).filter λP=>q4 P/\dd P⊆C):=by
   intro P hP;obtain⟨hg,hz⟩:=(J hP).2;obtain⟨C,H,I⟩:=h𝒞_cov (dd P) (de P)
    (dg hg)
   have x:C∉𝒞_large:=by intro t;apply hz;refine⟨f C,ze f t,?_⟩;simp only[f,dif_pos t];exact I
   have R:C∈𝒞_small:=by refine Q ⟨H,?_⟩;by_contra l9;exact x (Q ⟨H,not_lt.mp l9⟩)
   exact qh ⟨C,R,Q ⟨ya,hg,I⟩⟩
  calc #G<=∑C∈𝒞_small,#((q1 n).filter
        λP=>q4 P/\dd P⊆C):=
        (qk w).trans qq
   _<=∑C∈𝒞_small,n.factorial*2^#C:=qm λC _=>dm C
   _<=∑_C∈𝒞_small,n.factorial*2^(n^2/4-n^2/10^19):=by apply qm;intro C S;have la:=(J S).2;exact ye (y0 (by omega) la.le)
   _=#𝒞_small*(n.factorial*2^(n^2/4-n^2/10^19)):=by rw[qp,y7]
   _<=(#𝒞*n.factorial)*2^(n^2/4-n^2/10^19):=by
    have lb:#𝒞_small<=#𝒞:=qk (y9)
    calc #𝒞_small*(n.factorial*2^(n^2/4-n^2/10^19))=(#𝒞_small*n.factorial)*2^(n^2/4-n^2/10^19):=by ring
     _<=(#𝒞*n.factorial)*2^(n^2/4-n^2/10^19):=yd (yd lb)
   _<=2^(n^2/10^25)*2^(n^2/4-n^2/10^19):=yd h𝒞_fac_le
   _=2^(n^2/10^25+(n^2/4-n^2/10^19)):=by rw[←yf]
   _<=2^(n^2/4-n^2/(2*10^19)):=by
    apply y8;have i:n^2/10^25<=n^2/(4*10^19):=jz (by norm_num) (by norm_num);have b:n^2/(2*10^19)+n^2/(4*10^19)<=n^2/10^19:=by
     have ha:n^2/(2*10^19)*(2*10^19)<=n^2:=y2 _ _;have hb:n^2/(4*10^19)*(4*10^19)<=n^2:=y2 _ _;have hc:(n^2/(2*10^19)+n^2/(4*10^19))*10^19<=n^2:=by
      zify at ha hb ⊢;have lf:(0 : ℤ)<=(n : ℤ)^2:=by positivity
      linarith only[ha,hb,lf]
     exact (zv).mpr hc
    have h3:n^2/10^19<=n^2/4:=jz (by norm_num) (by norm_num);omega}
inductive _zS72|mk
def v2 {n:ℕ} (P:Rel n) (A B:l n) (g:ℕ):Prop:=∃x∈A,g<=#(B.filter λy=>P y x=true)/\g<=#(B.filter λy=>P x y=true)
def v3 {n:ℕ} (X₁ X₂ Y₁ Y₂ A₁ B₁:l n) (tag:Fin 3): Finset (d8 n):=if tag.val=0 then rd (d9 n) X₁ Y₂ else if tag.val=1 then rd (d9 n) X₂ Y₁ else rd (d9 n) A₁ Y₂∪rd (d9 n) X₂ B₁ ∪rd (d9 n) (X₁\A₁) (Y₁\B₁)
lemma v4 {n:ℕ} {P:Rel n} (L:q4 P) {X:l n} {g:ℕ} (lx:v2 P X Xᶜ g) (ly:v2 P Xᶜ X g): ∃q H E:l n,∃o G F:l n,∃tag:Fin 3,q⊆X/\H⊆X/\E⊆q/\o⊆Xᶜ/\G⊆Xᶜ/\F⊆o/\v3 q H o G E F tag⊆rd (d9 n) X Xᶜ/\g^2<=#(v3 q H o G E F tag)/\Disjoint (dd P) (v3 q H o G E F tag):=by{
classical
obtain⟨x,hg,a0,a1⟩:=lx;obtain⟨y,hh,a2,a3⟩:=ly;have M:Disjoint X Xᶜ:=k5;have h4:x≠y:=λh=>(qx.mp hh) (h ▸ hg);obtain⟨o,R,hd⟩:=wl a0;obtain⟨G,U,hr⟩:=wl a1;obtain⟨q,I,hf⟩:=wl a2;obtain⟨H,V,hs⟩:=wl a3;have f:q⊆X:=I.trans (y9);have t:H⊆X:=V.trans (y9);have i:o⊆Xᶜ:=R.trans (y9);have r:G⊆Xᶜ:=U.trans (y9);have Y:Disjoint q H:=by rw[qv];intro u j k;have p1:=(J (I j)).2;have p2:=(J (V k)).2;exact (qx.mp hh) ((L.2 u y p1 p2) ▸ f j)
have lu:Disjoint o G:=by rw[qv];intro v j k;have p1:=(J (R j)).2;have p2:=(J (U k)).2;exact (qx.mp (i j)) ((L.2 v x p1 p2).symm ▸ hg)
have z:∀S T:l n,S⊆X->T⊆Xᶜ->rd (d9 n) S T⊆rd (d9 n) X Xᶜ:=by
 intro S T lq lr e he;obtain⟨K,N⟩:=J he;refine Q ⟨K,?_⟩;rcases N with ⟨j,k⟩|⟨j,k⟩
 . exact yh ⟨lq j,lr k⟩
 . exact yi ⟨lr j,lq k⟩
have d:∀u v w:Fin n,u∈X->v∈Xᶜ->w≠u->w≠v->((P u w=true/\P w v=true)\/(P v w=true/\P w u=true))->∀e∈rd (d9 n) ({u}:l n) ({v}:l n),e∉dd P:=by
 intro u v w hu hv ls lt lj e he;have la:u≠v:=λh=>(qx.mp hv) (h ▸ hu);have lk:e=rn u v:=by
  obtain⟨K,N⟩:=J he;have lb:e.1 < e.2:=(J K).2;simp only[w6] at N;rcases N with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  . simp[rn,lb]
  . simp[rn,not_lt.mpr lb.le]
 rw[lk,rp la];rintro (⟨_,_,h8⟩|⟨_,_,h8⟩)
 . rcases lj with ⟨j,k⟩|⟨j,k⟩
   . rcases h8 w j k with rfl|rfl
     . exact ls rfl
     . exact lt rfl
   . have l4:P v u=true:=L.1.2 v w u j k;have l5:P u v=true:=(by assumption);exact la (L.2 u v l5 l4)
 . rcases lj with ⟨j,k⟩|⟨j,k⟩
   . have l5:P u v=true:=L.1.2 u w v j k;have l4:P v u=true:=(by assumption);exact la (L.2 u v l5 l4)
   . rcases h8 w j k with rfl|rfl
     . exact lt rfl
     . exact ls rfl
by_cases hq:P y x=true
·
 refine⟨q,H,∅,o,G,∅,⟨0,by omega⟩,f,t,w1 _,i,r,w1 _,?_,?_,?_⟩
 . simp only[v3,↓reduceIte];exact z q G f r
 . simp only[v3,↓reduceIte];rw[rt (M.mono f r),hf,hr,sq]
 . simp only[v3,↓reduceIte];rw[zp];intro e he;obtain⟨K,N⟩:=J he;have lz:=M.mono f r;rcases N with ⟨j,k⟩|⟨j,k⟩
   . have hz:P e.1 x=true:=L.1.2 e.1 y x (J (I j)).2 hq;have h5:P x e.2=true:=(J (U k)).2;have b:y≠e.1:=λh=>(qx.mp hh) (h ▸ f j);have c:y≠e.2:=λh=>h4 (L.2 x y (h ▸ h5) hq);have lc:P y e.2=true:=L.1.2 y x e.2 hq h5;exact d e.1 e.2 y (f j) (r k) b c
      (yh ⟨(J (I j)).2,lc⟩) e
      (Q ⟨K,yh ⟨j3 _,j3 _⟩⟩)
   . have hz:P e.2 x=true:=L.1.2 e.2 y x (J (I k)).2 hq;have h5:P x e.1=true:=(J (U j)).2;have b:y≠e.2:=λh=>(qx.mp hh) (h ▸ f k);have c:y≠e.1:=λh=>h4 (L.2 x y (h ▸ h5) hq);have lc:P y e.1=true:=L.1.2 y x e.1 hq h5;exact d e.2 e.1 y (f k) (r j) b c
      (yh ⟨(J (I k)).2,lc⟩) e
      (Q ⟨K,yi ⟨j3 _,j3 _⟩⟩)
. by_cases l7:P x y=true
  ·
   refine⟨q,H,∅,o,G,∅,⟨1,by omega⟩,f,t,w1 _,i,r,w1 _,?_,?_,?_⟩
   . simp only[v3,show (1:ℕ)≠0 by omega,↓reduceIte];exact z H o t i
   . simp only[v3,show (1:ℕ)≠0 by omega,↓reduceIte]
     rw[rt (M.mono t i),hs,hd,sq]
   . simp only[v3,show (1:ℕ)≠0 by omega,↓reduceIte]
     rw[zp];intro e he;obtain⟨K,N⟩:=J he;rcases N with ⟨j,k⟩|⟨j,k⟩
     . have ld:P e.2 x=true:=(J (R k)).2;have h6:P y e.1=true:=(J (V j)).2;have p:x≠e.1:=λh=>h4 (L.2 x y l7 (h ▸ h6));have D:x≠e.2:=λh=>(qx.mp (i k)) (h ▸ hg);have lf:P x e.1=true:=L.1.2 x y e.1 l7 h6;exact d e.1 e.2 x (t j) (i k) p D
        (yi ⟨ld,lf⟩) e
        (Q ⟨K,yh ⟨j3 _,j3 _⟩⟩)
     . have ld:P e.1 x=true:=(J (R j)).2;have h6:P y e.2=true:=(J (V k)).2;have p:x≠e.2:=λh=>h4 (L.2 x y l7 (h ▸ h6));have D:x≠e.1:=λh=>(qx.mp (i j)) (h ▸ hg);have lf:P x e.2=true:=L.1.2 x y e.2 l7 h6;exact d e.2 e.1 x (t k) (i j) p D
        (yi ⟨ld,lf⟩) e
        (Q ⟨K,yi ⟨j3 _,j3 _⟩⟩)
  ·
   let E:=q.filter λu=>∃v∈o,P u v=true;let F:=o.filter λv=>∃u∈q,P v u=true;have m:E⊆q:=y9;have a:F⊆o:=y9;let hi:=rd (d9 n) E G;let hj:=rd (d9 n) H F;let ht:=rd (d9 n) (q\E) (o\F);have ll:hi∪hj∪ht⊆rd (d9 n) X Xᶜ:=by
    refine wo (wo ?_ ?_) ?_
    . exact z E G (m.trans f) r
    . exact z H F t (a.trans i)
    . exact z (q\E) (o\F) (w3.trans f) (w3.trans i)
   have lv:Disjoint hi hj:=by
    rw[qv];intro e j k;rcases (J j).2 with ⟨Z,l8⟩|⟨l8,Z⟩ <;>
    rcases (J k).2 with ⟨h0,hb⟩|⟨hb,h0⟩
    . exact qv.mp Y (m Z) h0
    . exact (qx.mp (i (a hb))) (f (m Z))
    . exact (qx.mp (r l8)) (t h0)
    . exact qv.mp Y (m Z) h0
   have lm:Disjoint (hi∪hj) ht:=by
    rw[qv];intro e l9 h3;rcases (J h3).2 with ⟨W,h7⟩|⟨h7,W⟩
    . rcases qc l9 with j|k
      . rcases (J j).2 with ⟨Z,_⟩|⟨l8,_⟩
        . exact (qa W).2 Z
        . exact (qx.mp (r l8)) (f (qa W).1)
      . rcases (J k).2 with ⟨h0,_⟩|⟨hb,_⟩
        . exact qv.mp Y (qa W).1 h0
        . exact (qx.mp (i (a hb))) (f (qa W).1)
    . rcases qc l9 with j|k
      . rcases (J j).2 with ⟨Z,_⟩|⟨_,Z⟩
        . exact (qx.mp (i (qa h7).1)) (f (m Z))
        . exact (qa W).2 Z
      . rcases (J k).2 with ⟨h0,_⟩|⟨_,h0⟩
        . exact (qx.mp (i (qa h7).1)) (t h0)
        . exact qv.mp Y (qa W).1 h0
   have lg:g^2<=#(hi∪hj∪ht):=by rw[qs lm,qs lv,rt (M.mono (m.trans f) r),rt (M.mono t (a.trans i)),rt (M.mono (w3.trans f) (w3.trans i)),qu m,qu a,hf,hs,hd,hr];have ln:#E<=g:=hf ▸ qk m;have lo:#F<=g:=hd ▸ qk a;zify [ln,lo];nlinarith only[mul_nonneg (Nat.cast_nonneg (α:=ℤ) #E) (Nat.cast_nonneg (α:=ℤ) #F)]
   have lh:Disjoint (dd P) (hi∪hj∪ht):=by
    rw[zp];intro e he;rcases qc he with l9|h3
    . rcases qc l9 with j|k
      . obtain⟨K,N⟩:=J j;rcases N with ⟨Z,hv⟩|⟨hv,Z⟩
        . obtain⟨w,hm,l2⟩:=(J Z).2;have l0:P w x=true:=(J (R hm)).2;have hz:P e.1 x=true:=L.1.2 e.1 w x l2 l0;have h5:P x e.2=true:=(J (U hv)).2;have p:x≠e.1:=λh=>(qx.mp (i hm)) ((L.2 w x l0 (h ▸ l2)).symm ▸ hg);have D:x≠e.2:=λh=>(qx.mp (r hv)) (h ▸ hg);exact d e.1 e.2 x (f (m Z)) (r hv) p D
           (yh ⟨hz,h5⟩) e
           (Q ⟨K,yh ⟨j3 _,j3 _⟩⟩)
        . obtain⟨w,hm,l2⟩:=(J Z).2;have l0:P w x=true:=(J (R hm)).2;have hz:P e.2 x=true:=L.1.2 e.2 w x l2 l0;have h5:P x e.1=true:=(J (U hv)).2;have p:x≠e.2:=λh=>(qx.mp (i hm)) ((L.2 w x l0 (h ▸ l2)).symm ▸ hg);have D:x≠e.1:=λh=>(qx.mp (r hv)) (h ▸ hg);exact d e.2 e.1 x (f (m Z)) (r hv) p D
           (yh ⟨hz,h5⟩) e
           (Q ⟨K,yi ⟨j3 _,j3 _⟩⟩)
      . obtain⟨K,N⟩:=J k;rcases N with ⟨hu,hb⟩|⟨hb,hu⟩
        . obtain⟨w,hn,l3⟩:=(J hb).2;have l1:P w y=true:=(J (I hn)).2;have li:P e.2 y=true:=L.1.2 e.2 w y l3 l1;have h6:P y e.1=true:=(J (V hu)).2;have b:y≠e.1:=λh=>(qx.mp hh) (h ▸ t hu);have c:y≠e.2:=λh=>(qx.mp hh) ((L.2 w y l1 (h ▸ l3)) ▸ f hn);exact d e.1 e.2 y (t hu) (i (a hb)) b c
           (yi ⟨li,h6⟩) e
           (Q ⟨K,yh ⟨j3 _,j3 _⟩⟩)
        . obtain⟨w,hn,l3⟩:=(J hb).2;have l1:P w y=true:=(J (I hn)).2;have li:P e.1 y=true:=L.1.2 e.1 w y l3 l1;have h6:P y e.2=true:=(J (V hu)).2;have b:y≠e.2:=λh=>(qx.mp hh) (h ▸ t hu);have c:y≠e.1:=λh=>(qx.mp hh) ((L.2 w y l1 (h ▸ l3)) ▸ f hn);exact d e.2 e.1 y (t hu) (i (a hb)) b c
           (yi ⟨li,h6⟩) e
           (Q ⟨K,yi ⟨j3 _,j3 _⟩⟩)
    . obtain⟨K,N⟩:=J h3;intro lp;have lb:e.1 < e.2:=(J K).2;have h8:=(J lp).2;rcases N with ⟨W,h7⟩|⟨h7,W⟩
      . have hk:=(qa W).1;have h9:=(qa W).2;have hl:=(qa h7).1;have hc:=(qa h7).2;rcases h8 with ⟨hp,_,_⟩|⟨hp,_,_⟩
        . exact h9 (Q ⟨hk,e.2,hl,hp⟩)
        . exact hc (Q ⟨hl,e.1,hk,hp⟩)
      . have hk:=(qa W).1;have h9:=(qa W).2;have hl:=(qa h7).1;have hc:=(qa h7).2;rcases h8 with ⟨hp,_,_⟩|⟨hp,_,_⟩
        . exact hc (Q ⟨hl,e.2,hk,hp⟩)
        . exact h9 (Q ⟨hk,e.1,hl,hp⟩)
   refine⟨q,H,E,o,G,F,⟨2,by omega⟩,f,t,m,i,r,a,?_,?_,?_⟩
   . simp only[v3,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceIte]
     exact ll
   . simp only[v3,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceIte]
     exact lg
   . simp only[v3,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceIte]
     exact lh}
open Classical in
lemma v5 {n:ℕ} (hn:10^20<=n) {C:Finset (d8 n)} {X:l n} (a:v0 C X):
 let g:=n/10^9;
 #((q1 n).filter λP =>
  q4 P/\dd P⊆C/\v2 P X Xᶜ g/\v2 P Xᶜ X g)<=
  3*2^(6*n)*n.factorial*2^(n^2/4-3*(n^2/10^19)):=by{
classical
intro g;let f:=O X×ˢO X×ˢO X×ˢXᶜ.powerset×ˢXᶜ.powerset×ˢXᶜ.powerset ×ˢ
 (yo:Finset (Fin 3))
let d:=f.filter λq =>
 let j:=q.1;let k:=q.2.1;let m:=q.2.2.1;let o:=q.2.2.2.1;let r:=q.2.2.2.2.1;let t:=q.2.2.2.2.2.1;let b:=q.2.2.2.2.2.2;let F:=v3 j k o r m t b
 F⊆rd (d9 n) X Xᶜ/\g^2<=#F
let i (q:l n × l n × l n × l n ×
 l n × l n × Fin 3):Finset (d8 n):=
 let F:=v3 q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
 (rd (d9 n) X Xᶜ \ F)∪rc C X∪rc C Xᶜ
let G:=(q1 n).filter λP =>
 q4 P/\dd P⊆C/\v2 P X Xᶜ g/\v2 P Xᶜ X g
have R:G⊆d.biUnion (λq =>
 (q1 n).filter λP=>q4 P/\dd P⊆i q):=by
 intro P hP;obtain⟨K,E,W,Y⟩:=(J hP).2;obtain⟨j,k,m,o,r,t,b,L,Z,h0,M,h3,h5,v,N,p⟩:=v4 K W Y;let q:=(j,k,m,o,r,t,b);have D:q∈d:=by refine Q ⟨?_,v,N⟩;simp only[f,q,wb,wc,qw,and_true];exact⟨L,Z,h0.trans L,M,h3,h5.trans M⟩
 refine qh ⟨q,D,Q ⟨ya,K,?_⟩⟩;intro e he;have c:e∈C:=E he;have H:e∈d9 n:=a.1 c;have w:e∉v3 j k o r m t b:=qv.mp p he;by_cases x:e.1∈X<;>by_cases y:e.2∈X
 . exact yb (yc (Q ⟨c,x,y⟩))
 . exact yb (yb (qb
    ⟨Q ⟨H,yh ⟨x,qx.mpr y⟩⟩,w⟩))
 . exact yb (yb (qb
    ⟨Q ⟨H,yi ⟨qx.mpr x,y⟩⟩,w⟩))
 . exact yc (Q
    ⟨c,qx.mpr x,qx.mpr y⟩)
have z:∀q∈d,#(i q)<=n^2/4-3*(n^2/10^19):=by
 intro q T;obtain⟨_,v,N⟩:=J T;have I:#(rd (d9 n) X Xᶜ)<=n^2/4:=by
  rw[rt k5,jl,wt];have S:#X<=n:=(zt X);have h4:4*(#X*(n-#X))<=n^2:=by zify [S];nlinarith only[kn (2*(#X : ℤ)- (n : ℤ))]
  omega
 have U:#(i q)<=#(rd (d9 n) X Xᶜ)- g^2 +#(rc C X)+#(rc C Xᶜ):=by
  have V:#(rd (d9 n) X Xᶜ \ v3 q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)<=#(rd (d9 n) X Xᶜ)- g^2:=by rw[qu v];omega
  calc #(i q)<=#((rd (d9 n) X Xᶜ \ v3 q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)∪rc C X)+#(rc C Xᶜ):=qr _ _
   _<=#(rd (d9 n) X Xᶜ \ v3 q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)+#(rc C X)+#(rc C Xᶜ):=by
    have:=qr
     (rd (d9 n) X Xᶜ \ v3 q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)
     (rc C X)
    omega
   _<=_:=by omega
 have hc:5*(n^2/10^19)+4<=g^2:=by have x:n < g*10^9+10^9:=zx;have y:n^2/10^19*10^19<=n^2:=y2 _ _;nlinarith only[x,y,hn]
 have h9:=a.2.1;have ha:#(i q)<=n^2/4-g^2+(2*(n^2/10^19)+4):=by omega
 have h7:g^2<=n^2/4:=by
  have x:g*10^9<=n:=y2 _ _;have y:4*g^2<=n^2:=by nlinarith only[x]
  exact (zv).mpr (by linarith only[y])
 omega
have u:#d<=3*2^(6*n):=by
 calc #d<=#f:=qk (y9)
  _=2^#X*(2^#X*(2^#X*(2^#Xᶜ*(2^#Xᶜ*(2^#Xᶜ*3))))):=by simp[f,card_product,card_powerset]
  _=3*((2^#X*2^#X*2^#X)*(2^#Xᶜ*2^#Xᶜ*2^#Xᶜ)):=by ring
  _=3*2^(3*(#X+#Xᶜ)):=by rw[←yf,←yf,←yf,←yf,←yf];congr 2;ring
  _=3*2^(3*n):=by
   have : #X+#Xᶜ=n:=by rw[jm,wt]
   rw[this]
  _<=3*2^(6*n):=wy 3 (y0 (by omega) (by omega))
calc #G<=∑q∈d,#((q1 n).filter
      λP=>q4 P/\dd P⊆i q):=
      (qk R).trans qq
 _<=∑q∈d,n.factorial*2^#(i q):=qm λq _=>dm (i q)
 _<=∑_q∈d,n.factorial*2^(n^2/4-3*(n^2/10^19)):=qm λq T=>ye (y0 (by omega) (z q T))
 _=#d*(n.factorial*2^(n^2/4-3*(n^2/10^19))):=by rw[qp,y7]
 _<=(3*2^(6*n))*(n.factorial*2^(n^2/4-3*(n^2/10^19))):=yd u
 _=3*2^(6*n)*n.factorial*2^(n^2/4-3*(n^2/10^19)):=by ring}
def v6 {n:ℕ} (P:Rel n) (X:l n) (g:ℕ):l n:=Xᶜ.filter λy=>#(X.filter λx=>P x y=true) < g
def v7 {n:ℕ} (P:Rel n) (X:l n) (g:ℕ):l n:=Xᶜ \ v6 P X g
lemma v8 {n:ℕ} {P:Rel n} {X:l n} {g:ℕ} (i:¬v2 P Xᶜ X g) {y:Fin n} (m:y∈v7 P X g): #(X.filter λx=>P y x=true) < g:=by
 obtain⟨e,d⟩:=qa m;have j:g<=#(X.filter λx=>P x y=true):=by by_contra k;exact d (Q ⟨e,not_le.mp k⟩)
 by_contra f;exact i ⟨y,e,j,not_lt.mp f⟩
lemma v9 {n:ℕ} {P:Rel n} (t:q4 P) {X:l n} {g:ℕ} {a c:Fin n} (u:a∈v6 P X g) (v:c∈v7 P X g):P c a=false:=by{
by_contra f;have i:P c a=true:=zj f;have q:#(X.filter λx=>P x a=true) < g:=(J u).2;have r:g<=#(X.filter λx=>P x c=true):=by obtain⟨k,d⟩:=qa v;by_contra j;exact d (Q ⟨k,not_le.mp j⟩)
have e:(X.filter λx=>P x c=true)⊆(X.filter λx=>P x a=true):=by intro x w;obtain⟨m,o⟩:=J w;exact Q ⟨m,t.1.2 x c a o i⟩
have y:=qk e;omega}
def va {n:ℕ} (P:Rel n) (X Y_A:l n):Finset (d8 n):=(rd (d9 n) X Xᶜ).filter λe =>
 (e.1∈X/\e.2∈Y_A/\P e.1 e.2=true)\/
 (e.2∈X/\e.1∈Y_A/\P e.2 e.1=true)\/
 (e.1∈X/\e.2∈Xᶜ \ Y_A/\P e.2 e.1=true)\/
 (e.2∈X/\e.1∈Xᶜ \ Y_A/\P e.1 e.2=true)
lemma vb {n:ℕ} {P:Rel n} {X:l n} {g:ℕ} (r:¬v2 P Xᶜ X g): #(va P X (v6 P X g))<=g*#Xᶜ:=by{
let f:=v6 P X g;let t:=v7 P X g;have q:va P X f⊆Xᶜ.biUnion (λy =>
 if y∈f then (X.filter λx=>P x y=true).image (λx=>rn x y)
 else (X.filter λx=>P y x=true).image (λx=>rn x y)):=by
 intro e a;obtain⟨w,z⟩:=J a;have u:=(J w).1;have k:e.1 < e.2:=(J u).2;rcases z with ⟨i,d,j⟩|⟨i,d,j⟩|⟨i,d,j⟩|⟨i,d,j⟩
 . refine qh ⟨e.2,(J d).1,?_⟩;simp only[if_pos d,wh,wa];exact⟨e.1,⟨i,j⟩,by simp[rn,k]⟩
 . refine qh ⟨e.1,(J d).1,?_⟩;simp only[if_pos d,wh,wa];exact⟨e.2,⟨i,j⟩,by simp[rn,not_lt.mpr k.le]⟩
 . have m:e.2∈Xᶜ:=(qa d).1;have o:e.2∉f:=(qa d).2;refine qh ⟨e.2,m,?_⟩;simp only[if_neg o,wh,wa];exact⟨e.1,⟨i,j⟩,by simp[rn,k]⟩
 . have m:e.1∈Xᶜ:=(qa d).1;have o:e.1∉f:=(qa d).2;refine qh ⟨e.1,m,?_⟩;simp only[if_neg o,wh,wa];exact⟨e.2,⟨i,j⟩,by simp[rn,not_lt.mpr k.le]⟩
calc #(va P X f)<=∑y∈Xᶜ,#(if y∈f then (X.filter λx=>P x y=true).image (λx=>rn x y)
      else (X.filter λx=>P y x=true).image (λx=>rn x y)):=
      (qk q).trans qq
 _<=∑_y∈Xᶜ,g:=by
  apply qm;intro y b;split_ifs with hyA
  . exact j7.trans (J hyA).2.le
  . have v:y∈t:=qb ⟨b,hyA⟩;exact j7.trans (v8 r v).le
 _=g*#Xᶜ:=by rw[qp,y7,z3]}
open Classical in
lemma vc {n:ℕ} (hn:10^20<=n) {C:Finset (d8 n)} {X:l n} (l8:v0 C X):
 let g:=n/10^9
 let m:=n/10^6
 let d:=rd (d9 n) X Xᶜ
 let c:=4*n^2/10^7;
 #((q1 n).filter λP =>
  q4 P/\dd P⊆C/\¬v2 P Xᶜ X g/\
  (∃M:q0 n,#M=m/\(ry (λu v=>P u v=true) X M\/ry (λu v=>P u v=true) (v6 P X g) M\/ry (λu v=>P u v=true) (v7 P X g) M)))<=
  12*2^n*n.factorial*(n^2)^m *2^(31*(#d/(4*10^8)))*2^(2*(n^2/10^19)+4)*2^(#d-c/3):=by{
classical
intro g m d c;let rW:ℕ:=4*10^8;have F:Disjoint X Xᶜ:=k5;have h82:#X<=n:=(zt X);have h65:#Xᶜ=n-#X:=by rw[jl,wt]
have lb:#d=#X*#Xᶜ:=rt F;have ao:499*n/1000<=#X:=l8.2.2.1;have h83:#X<=n-499*n/1000:=l8.2.2.2;have h42:499*n/1000<=#Xᶜ:=by omega
have h84:#Xᶜ<=n-499*n/1000:=by omega
have ap:g*#Xᶜ<=#d/rW:=by
 rw[lb];have r:g*10^9<=n:=y2 _ _;have h3:g*#Xᶜ*rW<=#X*#Xᶜ:=by
  rw[km];apply wx;dsimp only[rW];have h43:499*n < #X*1000+1000:=by
   have:=zm (a:=499*n) (by norm_num:0 < 1000)
   linarith only[this,ao]
  linarith only[r,h43,hn]
 exact (zk (by positivity)).mpr h3
have h44:c+g*#Xᶜ<=m*min #X #Xᶜ:=by
 have h45:499*n/1000<=min #X #Xᶜ:=le_min ao h42;have hYn:#Xᶜ<=n:=(zt _);have hm1:n < m*10^6+10^6:=zx;have hg1:g*10^9<=n:=y2 _ _;have hK1:c*10^7<=4*n^2:=y2 _ _;have h16:499*n < min #X #Xᶜ*1000+1000:=by
  have:=zm (a:=499*n) (by norm_num:0 < 1000)
  linarith only[this,h45]
 nlinarith only[hYn,hm1,hg1,hK1,h16,hn]
let t (l5:Fin 3) (M:q0 n) (W:Finset (d8 n)):
 Finset (d8 n × d8 n):=
 if l5.val=0 then ((M×ˢXᶜ).filter λpy=>rn py.1.1 py.2∉W/\rn py.1.2 py.2∉W).image
  λpy=>(rn py.1.1 py.2,rn py.1.2 py.2)
 else ((M×ˢX).filter λpx=>rn px.2 px.1.1∉W/\rn px.2 px.1.2∉W).image
  λpx=>(rn px.2 px.1.1,rn px.2 px.1.2)
have lc:∀(l5:Fin 3) (M:q0 n) (W:Finset (d8 n)),#M=m->#W<=g*#Xᶜ->(if l5.val=0 then (∀p∈M,p.1∈X/\p.2∈X/\p.1≠p.2)
 else (∀p∈M,p.1∈Xᶜ/\p.2∈Xᶜ/\p.1≠p.2))->
 (∀p∈M,∀q∈M,p≠q->p.1≠q.1/\p.1≠q.2/\p.2≠q.1/\p.2≠q.2)->
 let Fp:=t l5 M W
 c<=#Fp/\
 (∀q∈Fp,q.1∈d/\q.2∈d/\q.1≠q.2)/\
 (∀h7∈Fp,∀h8∈Fp,h7≠h8->h7.1≠h8.1/\h7.1≠h8.2/\h7.2≠h8.1/\h7.2≠h8.2):=by
 intro l5 M W L h72 I D;by_cases ac:l5.val=0
 . simp only[t,if_pos ac] at I ⊢;let S:=(M×ˢXᶜ).filter λpy=>rn py.1.1 py.2∉W/\rn py.1.2 py.2∉W;let f:(Fin n × Fin n)× Fin n->d8 n × d8 n:=λpy=>(rn py.1.1 py.2,rn py.1.2 py.2);have R:∀a∈M×ˢXᶜ,∀b∈M×ˢXᶜ,a≠b->(f a).1≠(f b).1/\(f a).1≠(f b).2/\(f a).2≠(f b).1/\(f a).2≠(f b).2:=by
    intro⟨p,ls⟩ Y ⟨q,lt⟩ hb a1;obtain⟨T,af⟩:=q6 Y;obtain⟨E,ag⟩:=q6 hb;have hc:=I p T;have ad:=I q E;have z:∀Z h0 h5 h6:Fin n,Z∈X->h0∈X->h5∈Xᶜ->h6∈Xᶜ->rn Z h5=rn h0 h6->Z=h0/\h5=h6:=by
     intro Z h0 h5 h6 b1 hu2 hv1 b2 i;rcases rq i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     . exact⟨rfl,rfl⟩
     . exact yj b1 (qx.mp b2)
    refine⟨?_,?_,?_,?_⟩<;>intro i
    . obtain⟨r,N⟩:=z p.1 q.1 ls lt hc.1 ad.1 af ag i;subst N;by_cases w:p=q
      . exact a1 (by subst w;rfl)
      . exact (D p T q E w).1 r
    . obtain⟨r,N⟩:=z p.1 q.2 ls lt hc.1 ad.2.1 af ag i;by_cases w:p=q
      . subst w;exact hc.2.2 r
      . exact (D p T q E w).2.1 r
    . obtain⟨r,N⟩:=z p.2 q.1 ls lt hc.2.1 ad.1 af ag i;by_cases w:p=q
      . subst w;exact hc.2.2 r.symm
      . exact (D p T q E w).2.2.1 r
    . obtain⟨r,N⟩:=z p.2 q.2 ls lt hc.2.1 ad.2.1 af ag i;subst N;by_cases w:p=q
      . exact a1 (by subst w;rfl)
      . exact (D p T q E w).2.2.2 r
   have ld:Set.InjOn f ↑S:=by
    intro a Y b hb i;by_contra K;exact (R a (y9 Y) b (y9 hb) K).1
     (yk Prod.fst i)
   have aj:#((M×ˢXᶜ)\S)<=#W:=by
    let hf:((Fin n × Fin n)× Fin n)->d8 n:=λpy =>
     if rn py.1.1 py.2∈W then rn py.1.1 py.2 else rn py.1.2 py.2
    have hr:∀a∈(M×ˢXᶜ)\S,hf a∈W:=by
     intro a Y;obtain⟨a2,lh⟩:=qa Y;have a6:¬(rn a.1.1 a.2∉W/\rn a.1.2 a.2∉W):=λh=>lh (Q ⟨a2,h⟩);dsimp only[hf];split_ifs with r
     . exact r
     . by_contra N;exact a6 ⟨r,N⟩
    have hi:Set.InjOn hf ↑((M×ˢXᶜ)\S):=by
     intro a Y b hb i;by_contra K;have h4:=R a (qa Y).1 b (qa hb).1 K;dsimp only[hf] at i;split_ifs at i
     . exact h4.1 i
     . exact h4.2.1 i
     . exact h4.2.2.1 i
     . exact h4.2.2.2 i
    exact qy hf hr hi
   have le:c<=#(S.image f):=by
    rw[w9 ld];have a7:S⊆M×ˢXᶜ:=y9;have aq:=j5 a7;have h17:#(M×ˢXᶜ)=m*#Xᶜ:=by rw[qn,L]
    have l1:min #X #Xᶜ<=#Xᶜ:=min_le_right _ _;have ak:m*min #X #Xᶜ<=m*#Xᶜ:=wy m l1;omega
   refine⟨le,?_,?_⟩
   . intro q E;obtain⟨⟨p,y⟩,hpy,rfl⟩:=qi E;obtain⟨T,hy⟩:=q6 (J hpy).1;have hc:=I p T;refine⟨rr F hc.1 hy,rr F hc.2.1 hy,?_⟩;intro i;rcases rq i with ⟨r,_⟩|⟨r,_⟩
     . exact hc.2.2 r
     . exact (qx.mp hy) (r ▸ hc.1)
   . intro h7 hm h8 ho K;obtain⟨a,Y,rfl⟩:=qi hm;obtain⟨b,hb,rfl⟩:=qi ho;exact R a (J Y).1 b (J hb).1 (λh=>K (h ▸ rfl))
 . simp only[t,if_neg ac] at I ⊢;let S:=(M×ˢX).filter λpx=>rn px.2 px.1.1∉W/\rn px.2 px.1.2∉W;let f:(Fin n × Fin n)× Fin n->d8 n × d8 n:=λpx=>(rn px.2 px.1.1,rn px.2 px.1.2);have R:∀a∈M×ˢX,∀b∈M×ˢX,a≠b->(f a).1≠(f b).1/\(f a).1≠(f b).2/\(f a).2≠(f b).1/\(f a).2≠(f b).2:=by
    intro⟨p,lu⟩ Y ⟨q,lv⟩ hb a1;obtain⟨T,ah⟩:=q6 Y;obtain⟨E,ai⟩:=q6 hb;have hg:=I p T;have ae:=I q E;have z:∀Z h0 h5 h6:Fin n,Z∈X->h0∈X->h5∈Xᶜ->h6∈Xᶜ->rn Z h5=rn h0 h6->Z=h0/\h5=h6:=by
     intro Z h0 h5 h6 b1 hu2 hv1 b2 i;rcases rq i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     . exact⟨rfl,rfl⟩
     . exact yj b1 (qx.mp b2)
    refine⟨?_,?_,?_,?_⟩<;>intro i
    . obtain⟨r,N⟩:=z lu lv p.1 q.1 ah ai hg.1 ae.1 i;subst r;by_cases w:p=q
      . exact a1 (by subst w;rfl)
      . exact (D p T q E w).1 N
    . obtain⟨r,N⟩:=z lu lv p.1 q.2 ah ai hg.1 ae.2.1 i;by_cases w:p=q
      . subst w;exact hg.2.2 N
      . exact (D p T q E w).2.1 N
    . obtain⟨r,N⟩:=z lu lv p.2 q.1 ah ai hg.2.1 ae.1 i;by_cases w:p=q
      . subst w;exact hg.2.2 N.symm
      . exact (D p T q E w).2.2.1 N
    . obtain⟨r,N⟩:=z lu lv p.2 q.2 ah ai hg.2.1 ae.2.1 i;subst r;by_cases w:p=q
      . exact a1 (by subst w;rfl)
      . exact (D p T q E w).2.2.2 N
   have ld:Set.InjOn f ↑S:=by
    intro a Y b hb i;by_contra K;exact (R a (y9 Y) b (y9 hb) K).1
     (yk Prod.fst i)
   have aj:#((M×ˢX)\S)<=#W:=by
    let hf:((Fin n × Fin n)× Fin n)->d8 n:=λpx =>
     if rn px.2 px.1.1∈W then rn px.2 px.1.1 else rn px.2 px.1.2
    have hr:∀a∈(M×ˢX)\S,hf a∈W:=by
     intro a Y;obtain⟨a2,lh⟩:=qa Y;have a6:¬(rn a.2 a.1.1∉W/\rn a.2 a.1.2∉W):=λh=>lh (Q ⟨a2,h⟩);dsimp only[hf];split_ifs with r
     . exact r
     . by_contra N;exact a6 ⟨r,N⟩
    have hi:Set.InjOn hf ↑((M×ˢX)\S):=by
     intro a Y b hb i;by_contra K;have h4:=R a (qa Y).1 b (qa hb).1 K;dsimp only[hf] at i;split_ifs at i
     . exact h4.1 i
     . exact h4.2.1 i
     . exact h4.2.2.1 i
     . exact h4.2.2.2 i
    exact qy hf hr hi
   have le:c<=#(S.image f):=by
    rw[w9 ld];have a7:S⊆M×ˢX:=y9;have aq:=j5 a7;have h17:#(M×ˢX)=m*#X:=by rw[qn,L]
    have l1:min #X #Xᶜ<=#X:=min_le_left _ _;have ak:m*min #X #Xᶜ<=m*#X:=wy m l1;omega
   refine⟨le,?_,?_⟩
   . intro q E;obtain⟨⟨p,x⟩,hpx,rfl⟩:=qi E;obtain⟨T,hx⟩:=q6 (J hpx).1;have hg:=I p T;refine⟨rr F hx hg.1,rr F hx hg.2.1,?_⟩;intro i;rcases rq i with ⟨_,N⟩|⟨r,_⟩
     . exact hg.2.2 N
     . exact (qx.mp hg.2.1) (r ▸ hx)
   . intro h7 hm h8 ho K;obtain⟨a,Y,rfl⟩:=qi hm;obtain⟨b,hb,rfl⟩:=qi ho;exact R a (J Y).1 b (J hb).1 (λh=>K (h ▸ rfl))
let hj:=((yo:q0 n).powersetCard m).filter λM =>
 ∀p∈M,∀q∈M,p≠q->p.1≠q.1/\p.1≠q.2/\p.2≠q.1/\p.2≠q.2
let hk:=(O d).filter λW=>#W<=#d/rW;let j:=((yo:Finset (Fin 3))×ˢXᶜ.powerset×ˢhj×ˢhk).filter λp =>
 let l5:=p.1;let M:=p.2.2.1;let W:=p.2.2.2;
 #W<=g*#Xᶜ/\
 (if l5.val=0 then (∀e∈M,e.1∈X/\e.2∈X/\e.1≠e.2)
  else (∀e∈M,e.1∈Xᶜ/\e.2∈Xᶜ/\e.1≠e.2))
let lo:=rc C X∪rc C Xᶜ;let Bad:=(q1 n).filter λP =>
 q4 P/\dd P⊆C/\¬v2 P Xᶜ X g/\
 (∃M:q0 n,#M=m/\(ry (λu v=>P u v=true) X M\/ry (λu v=>P u v=true) (v6 P X g) M\/ry (λu v=>P u v=true) (v7 P X g) M))
let V (p:Fin 3 × l n × q0 n × Finset (d8 n)):Finset (Rel n):=
 let Fp:=t p.1 p.2.2.1 p.2.2.2
 (q1 n).filter λP =>
  q4 P/\dd P⊆C/\
  ∀q∈Fp,¬(q.1∈dd P/\q.2∈dd P)
have h46:Bad⊆j.biUnion V:=by
 intro P hP;obtain⟨li,la,hno,M,L,b4⟩:=(J hP).2;let l6:=v6 P X g;let W:=va P X l6;have ar:W⊆d:=y9;have l9:#W<=g*#Xᶜ:=vb hno;have lr:W∈hk:=Q ⟨q9 ar,l9.trans ap⟩;have G:∀u∈X,∀v∈l6,rn u v∉W->P u v=false:=by
  intro u hu v hv lw;by_contra K;have T:P u v=true:=zj K;have l2:rn u v∈d:=rr F hu (J hv).1;apply lw;refine Q ⟨l2,?_⟩;simp only[rn];split_ifs
  . exact yh ⟨hu,hv,T⟩
  . exact yi (yh ⟨hu,hv,T⟩)
 have H:∀u∈X,∀v∈Xᶜ \ l6,rn u v∉W->P v u=false:=by
  intro u hu v hv lw;by_contra K;have T:P v u=true:=zj K;have l2:rn u v∈d:=rr F hu (qa hv).1;apply lw;refine Q ⟨l2,?_⟩;simp only[rn];split_ifs
  . exact yi (yi (yh ⟨hu,hv,T⟩))
  . exact yi (yi (yi ⟨hu,hv,T⟩))
 rcases b4 with a3|a4|a5
 . let o:Fin 3 × l n × q0 n × Finset (d8 n):=
    (⟨0,by omega⟩,l6,M,W)
   have hs:o∈j:=by
    refine Q ⟨?_,l9,by simp only[o,↓reduceIte];exact λe he=>⟨(a3.1 e he).1,(a3.1 e he).2.1,(a3.1 e he).2.2.1⟩⟩
    refine q7 ⟨ya,q7
     ⟨q9 (y9),q7
      ⟨Q ⟨w8.mpr ⟨w2 _,L⟩,a3.2⟩,lr⟩⟩⟩
   refine qh ⟨o,hs,Q ⟨ya,li,la,?_⟩⟩;intro q E ⟨hw,hz⟩;simp only[o,t,↓reduceIte,wh,wa,wb] at E;obtain⟨⟨⟨u,v⟩,y⟩,⟨⟨h59,be⟩,l3,l4⟩,rfl⟩:=E;obtain⟨huX,hvX,huv,h12⟩:=a3.1 (u,v) h59;have huy:u≠y:=λh=>(qx.mp be) (h ▸ huX);have hvy:v≠y:=λh=>(qx.mp be) (h ▸ hvX);rw[rp huy] at hw;rw[rp hvy] at hz;by_cases as:y∈l6
   . have lf:=G u huX y as l3;have lg:=G v hvX y as l4;have h47:dc P y u:=hw.resolve_left (λh=>y5 (lf.symm.trans h.1));have h48:dc P y v:=hz.resolve_left (λh=>y5 (lg.symm.trans h.1));rcases h48.2.2 u h47.1 h12 with rfl|rfl
     . exact huy rfl
     . exact huv rfl
   . have hyC:y∈Xᶜ \ l6:=qb ⟨be,as⟩;have lf:=H u huX y hyC l3;have lg:=H v hvX y hyC l4;have h49:dc P u y:=hw.resolve_right (λh=>y5 (lf.symm.trans h.1));have h50:dc P v y:=hz.resolve_right (λh=>y5 (lg.symm.trans h.1));rcases h49.2.2 v h12 h50.1 with rfl|rfl
     . exact huv rfl
     . exact hvy rfl
 . let o:Fin 3 × l n × q0 n × Finset (d8 n):=
    (⟨1,by omega⟩,l6,M,W)
   have hs:o∈j:=by
    refine Q ⟨?_,l9,by
     simp only[o,show (1:ℕ)≠0 by omega,↓reduceIte]
     exact λe he=>⟨(J (a4.1 e he).1).1,(J (a4.1 e he).2.1).1,(a4.1 e he).2.2.1⟩⟩
    refine q7 ⟨ya,q7
     ⟨q9 (y9),q7
      ⟨Q ⟨w8.mpr ⟨w2 _,L⟩,a4.2⟩,lr⟩⟩⟩
   refine qh ⟨o,hs,Q ⟨ya,li,la,?_⟩⟩;intro q E ⟨hw,hz⟩;simp only[o,t,show (1:ℕ)≠0 by omega,↓reduceIte,wh,wa,wb] at E
   obtain⟨⟨⟨lx,lj⟩,x⟩,⟨⟨a2,l0⟩,l3,l4⟩,rfl⟩:=E;obtain⟨ha1,ha2,h60,h27⟩:=a4.1 (lx,lj) a2;have h51:x≠lx:=λh=>(qx.mp (J ha1).1) (h ▸ l0);have au:x≠lj:=λh=>(qx.mp (J ha2).1) (h ▸ l0);rw[rp h51] at hw;rw[rp au] at hz;have lf:=G x l0 lx ha1 l3;have lg:=G x l0 lj ha2 l4;have h18:dc P lx x:=hw.resolve_left (λh=>y5 (lf.symm.trans h.1));have h19:dc P lj x:=hz.resolve_left (λh=>y5 (lg.symm.trans h.1));rcases h18.2.2 lj h27 h19.1 with rfl|rfl
   . exact h60 rfl
   . exact au.symm rfl
 . let o:Fin 3 × l n × q0 n × Finset (d8 n):=
    (⟨2,by omega⟩,l6,M,W)
   have hs:o∈j:=by
    refine Q ⟨?_,l9,by
     simp only[o,show (2:ℕ)≠0 by omega,↓reduceIte]
     exact λe he=>⟨(qa (a5.1 e he).1).1,(qa (a5.1 e he).2.1).1,(a5.1 e he).2.2.1⟩⟩
    refine q7 ⟨ya,q7
     ⟨q9 (y9),q7
      ⟨Q ⟨w8.mpr ⟨w2 _,L⟩,a5.2⟩,lr⟩⟩⟩
   refine qh ⟨o,hs,Q ⟨ya,li,la,?_⟩⟩;intro q E ⟨hw,hz⟩;simp only[o,t,show (2:ℕ)≠0 by omega,↓reduceIte,wh,wa,wb] at E
   obtain⟨⟨⟨lk,ly⟩,x⟩,⟨⟨hcM,l0⟩,l3,l4⟩,rfl⟩:=E;obtain⟨h13,h14,h61,h28⟩:=a5.1 (lk,ly) hcM;have av:x≠lk:=λh=>(qx.mp (qa h13).1) (h ▸ l0);have h52:x≠ly:=λh=>(qx.mp (qa h14).1) (h ▸ l0);rw[rp av] at hw;rw[rp h52] at hz;have lf:=H x l0 lk h13 l3;have lg:=H x l0 ly h14 l4;have h20:dc P x lk:=hw.resolve_right (λh=>y5 (lf.symm.trans h.1));have h21:dc P x ly:=hz.resolve_right (λh=>y5 (lg.symm.trans h.1));rcases h21.2.2 lk h20.1 h28 with rfl|rfl
   . exact av rfl
   . exact h61 rfl
have lz:∀p∈j,#(V p)<=n.factorial*2^(2*(n^2/10^19)+4)*2^(#d-c/3):=by
 intro p T;obtain⟨h15,h62,I⟩:=J T;have aw:=(q6 (q6 (q6 h15).2).2).1;have L:#(p.2.2.1)=m:=(w8.mp (J aw).1).2;have D:=(J aw).2;have l7:=lc p.1 p.2.2.1 p.2.2.2 L h62 I D
 generalize hFp_eq:t p.1 p.2.2.1 p.2.2.2=Fp at l7
 have hh:∀P∈V p,q4 P/\dd P⊆C/\∀q∈Fp,¬(q.1∈dd P/\q.2∈dd P):=by intro P hP;rw[←hFp_eq];exact (J hP).2
 let k:=(O d).filter λS=>∀q∈Fp,¬(q.1∈S/\q.2∈S);let ht:=(yo:Finset (Equiv.Perm (Fin n)))×ˢO lo×ˢk;let φ : Rel n->Equiv.Perm (Fin n)× Finset (d8 n)× Finset (d8 n):=λP =>
  if li:q4 P then (Classical.choose (dj li),dd P∩lo,dd P∩d)
  else (Equiv.refl _,∅,∅)
 have hr:∀P∈V p,φ P∈ht:=by intro P hP;obtain⟨li,la,h29⟩:=hh P hP;simp only[φ,dif_pos li,ht,wb,qw,z5,wc,wa,k];refine⟨z9,z9,?_⟩;intro q E ⟨r,N⟩;exact h29 q E ⟨(ws.mp r).1,(ws.mp N).1⟩
 have ld:Set.InjOn φ ↑(V p):=by
  intro aa hm ab ho i;obtain⟨ll,h30,_⟩:=hh aa hm;obtain⟨lm,h31,_⟩:=hh ab ho;simp only[φ,dif_pos ll,dif_pos lm,yx] at i;obtain⟨hπ,hin,hcr⟩:=i;have al:dd aa=dd ab:=by
   have lp:∀P:Rel n,dd P⊆C->dd P=(dd P∩lo)∪(dd P∩d):=by
    intro P hPC;ext e;simp only[wf,ws,lo,d,rc,rd,wa,qx];constructor
    . intro he;have ay:=hPC he;have heA:=l8.1 ay;by_cases a:e.1∈X<;>by_cases b:e.2∈X
      . exact yh ⟨he,yh ⟨ay,a,b⟩⟩
      . exact yi ⟨he,heA,yh ⟨a,b⟩⟩
      . exact yi ⟨he,heA,yi ⟨a,b⟩⟩
      . exact yh ⟨he,yi ⟨ay,a,b⟩⟩
    . rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
   rw[lp aa h30,lp ab h31,hin,hcr]
  have hπ₁:=zg (dj ll);have hπ₂:=zg (dj lm);rw[←hπ] at hπ₂;exact dl ll lm hπ₁ hπ₂ al
 have az:#k<=2^(#d-c/3):=by
  have r:=rx d Fp l7.2.1 l7.2.2;have N:=rl #Fp;have h53:2*#Fp<=#d:=by
   let U:=Fp.biUnion λq=>({q.1,q.2}:Finset (d8 n));have h22:U⊆d:=by
    intro e he;obtain⟨q,E,i⟩:=qg he;simp only[w5,w6] at i;rcases i with rfl|rfl
    . exact (l7.2.1 q E).1
    . exact (l7.2.1 q E).2.1
   have hpw:Set.PairwiseDisjoint (↑Fp:Set (d8 n × d8 n))
    (λq=>({q.1,q.2}:Finset (d8 n))):=by
    intro h7 hm h8 ho K;dsimp only[Function.onFun];rw[qv];intro e he1 he2;have hd:=l7.2.2 h7 hm h8 ho K;simp only[w5,w6] at he1 he2;rcases he1 with rfl|rfl<;>rcases he2 with h|h
    . exact hd.1 h
    . exact hd.2.1 h
    . exact hd.2.2.1 h
    . exact hd.2.2.2 h
   have b0:#U=2*#Fp:=by
    rw[card_biUnion hpw];have h2e:∀q∈Fp,#({q.1,q.2}:Finset (d8 n))=2:=λq E=>by
     rw[zd (by simp[(l7.2.1 q E).2.2]),card_singleton]
    rw[wj rfl h2e,qp,y7,z3]
   exact b0 ▸ qk h22
  have h54:#k*2^(#Fp/3)<=2^#d:=by
   calc #k*2^(#Fp/3)<=(3^#Fp*2^(#d-2*#Fp))*2^(#Fp/3):=yd r
    _=(3^#Fp*2^(#Fp/3))*2^(#d-2*#Fp):=by ring
    _<=4^#Fp*2^(#d-2*#Fp):=yd N
    _=2^(2*#Fp)*2^(#d-2*#Fp):=by
     rw[show (4:ℕ)=2^2 by norm_num,←yg]
    _=2^#d:=by rw[←yf,Nat.add_sub_of_le h53]
  have am:#Fp/3<=#d:=(zc _ _).trans (by omega);have h55:#k*2^(#Fp/3)<=2^(#d-#Fp/3)*2^(#Fp/3):=by rw[←yf,ja am];exact h54
  have h56:#k<=2^(#d-#Fp/3):=y3 h55 (by positivity);have a0:c/3<=#Fp/3:=zb l7.1;exact h56.trans (y8 (Nat.sub_le_sub_left a0 _))
 have an:#lo<=2*(n^2/10^19)+4:=(qr _ _).trans l8.2.1
 calc #(V p)<=#ht:=qy φ hr ld
  _=n.factorial*(2^#lo*#k):=by simp[ht,card_product,card_powerset,Fintype.card_perm,Fintype.card_fin]
  _<=n.factorial*(2^(2*(n^2/10^19)+4)*2^(#d-c/3)):=ye (wz (y0 (by omega) an) az)
  _=n.factorial*2^(2*(n^2/10^19)+4)*2^(#d-c/3):=by ring
have h24:#hj<=(n^2)^m:=by
 calc #hj<=#((yo:q0 n).powersetCard m):=qk (y9)
  _=(n^2).choose m:=by rw[wp,wq,Fintype.card_prod,wt,sq]
  _<=(n^2)^m:=by
   have h25:(n^2).choose m*m.factorial=(n^2).descFactorial m:=(Nat.mul_comm _ _).trans (zq _ _).symm
   calc (n^2).choose m<=(n^2).choose m*m.factorial:=zn _ (jq m)
    _=(n^2).descFactorial m:=h25
    _<=(n^2)^m:=jb _ _
have h26:#hk<=4*2^(31*(#d/rW)):=rk d rW (by norm_num) (by norm_num);have ln:#j<=12*2^n*(n^2)^m*2^(31*(#d/rW)):=by
 have r:#j<=3*(2^#Xᶜ*(#hj*#hk)):=by
  calc #j<=#((yo:Finset (Fin 3))×ˢXᶜ.powerset×ˢhj×ˢhk):=qk (y9)
   _=3*(2^#Xᶜ*(#hj*#hk)):=by simp[card_product,card_powerset]
 have h63:#Xᶜ<=n:=(zt _)
 calc #j<=3*(2^#Xᶜ*(#hj*#hk)):=r
  _<=3*(2^n*((n^2)^m*(4*2^(31*(#d/rW))))):=by gcongr;norm_num
  _=12*2^n*(n^2)^m*2^(31*(#d/rW)):=by ring
calc #Bad<=∑p∈j,#(V p):=(qk h46).trans qq
 _<=∑_p∈j,n.factorial*2^(2*(n^2/10^19)+4)*2^(#d-c/3):=qm lz
 _=#j*(n.factorial*2^(2*(n^2/10^19)+4)*2^(#d-c/3)):=by rw[qp,y7]
 _<=(12*2^n*(n^2)^m*2^(31*(#d/rW)))*(n.factorial*2^(2*(n^2/10^19)+4)*2^(#d-c/3)):=yd ln
 _=12*2^n*n.factorial*(n^2)^m *2^(31*(#d/rW))*2^(2*(n^2/10^19)+4)*2^(#d-c/3):=by ring}
open Classical in
lemma vd {n:ℕ} (hn:10^20<=n) {C:Finset (d8 n)} {X:l n} (H:v0 C X):
 let g:=n/10^9
 let m:=n/10^6
 let d:=rd (d9 n) X Xᶜ
 let i:=4*n^2/10^7;
 #((q1 n).filter λP =>
  q4 P/\dd P⊆C/\¬v2 P Xᶜ X g/\
  ∃X':l n,X'⊆X/\495*n/1000<=#X'/\(∀u∈X',∀v∈X',P u v=true->u=v)/\∃Bad:l n,Bad⊆Xᶜ/\#Bad=m/\∀y∈Bad,(y∈v6 P X g/\∃x∈X',P x y=true)\/(y∈v7 P X g/\∃x∈X',P y x=true))<=
  4*2^n*n.factorial *2^(31*(#d/(4*10^8)))*2^(2*(n^2/10^19)+4)*2^(#d-i):=by{
classical
intro g m d i;let rW:ℕ:=4*10^8;have T:Disjoint X Xᶜ:=k5;have l9:#X<=n:=(zt X);have hx:#Xᶜ=n-#X:=by rw[jl,wt]
have I:#d=#X*#Xᶜ:=rt T;have hq:499*n/1000<=#X:=H.2.2.1;have la:#X<=n-499*n/1000:=H.2.2.2;have lb:#Xᶜ<=n-499*n/1000:=by omega
have hb:g*#Xᶜ<=#d/rW:=by
 rw[I];have w:g*10^9<=n:=y2 _ _;have h3:g*#Xᶜ*rW<=#X*#Xᶜ:=by
  rw[km];apply wx;dsimp only[rW];have hr:499*n < #X*1000+1000:=by
   have:=zm (a:=499*n) (by norm_num:0 < 1000)
   linarith only[this,hq]
  linarith only[w,hr,hn]
 exact (zk (by positivity)).mpr h3
let K:=(O d).filter λW=>#W<=#d/rW;let f:=(O X×ˢXᶜ.powerset×ˢK).filter λp =>
 495*n/1000<=#(p.1)/\#(p.2.1)=m/\#(p.2.2)<=g*#Xᶜ
let U (p:l n × l n × Finset (d8 n)):Finset (d8 n):=
 (d\(rd (d9 n) p.1 p.2.1\p.2.2))∪rc C X∪rc C Xᶜ
let hc:=(q1 n).filter λP =>
 q4 P/\dd P⊆C/\¬v2 P Xᶜ X g/\
 ∃X':l n,X'⊆X/\495*n/1000<=#X'/\(∀u∈X',∀v∈X',P u v=true->u=v)/\∃Bad:l n,Bad⊆Xᶜ/\#Bad=m/\∀y∈Bad,(y∈v6 P X g/\∃x∈X',P x y=true)\/(y∈v7 P X g/\∃x∈X',P y x=true)
have hs:hc⊆f.biUnion (λp =>
 (q1 n).filter λP=>q4 P/\dd P⊆U p):=by
 intro P hP;obtain⟨E,hl,l6,X',q,ha,z,Bad,j,h7,L⟩:=(J hP).2;let hy:=v6 P X g;let W:=va P X hy;have hd:W⊆d:=y9;have h8:#W<=g*#Xᶜ:=vb l6;have hj:(X',Bad,W)∈f:=by refine Q ⟨?_,ha,h7,h8⟩;exact q7 ⟨q9 q,q7 ⟨q9 j,Q ⟨q9 hd,h8.trans hb⟩⟩⟩
 refine qh ⟨(X',Bad,W),hj,Q ⟨ya,E,?_⟩⟩;intro e he;have hf:e∈C:=hl he;have b:e∈d9 n:=H.1 hf;by_cases w:e.1∈X<;>by_cases c:e.2∈X
 . exact yb (yc (Q ⟨hf,w,c⟩))
 . refine yb (yb (qb
    ⟨Q ⟨b,yh ⟨w,qx.mpr c⟩⟩,?_⟩))
   intro Y;obtain⟨F,h0⟩:=qa Y;rcases (J F).2 with ⟨G,V⟩|⟨V,G⟩
   . have Z:e.1 < e.2:=(J b).2;have D:=(J he).2;rcases L e.2 V with ⟨hh,x0,M,N⟩|⟨hi,x0,M,R⟩
     . have r:P e.1 e.2=false:=by
        by_contra k;have o:P e.1 e.2=true:=zj k;exact h0 (Q ⟨Q ⟨b,yh ⟨w,qx.mpr c⟩⟩,yh ⟨w,hh,o⟩⟩)
       have t:P e.2 e.1=false:=by by_contra k;have o:P e.2 e.1=true:=zj k;have h5:x0=e.1:=z x0 M e.1 G (E.1.2 x0 e.2 e.1 N o);subst h5;exact Z.ne (E.2 e.1 e.2 N o)
       rcases D with h|h
       . exact y5 (r.symm.trans h.1)
       . exact y5 (t.symm.trans h.1)
     . have t:P e.2 e.1=false:=by
        by_contra k;have o:P e.2 e.1=true:=zj k;exact h0 (Q ⟨Q ⟨b,yh ⟨w,qx.mpr c⟩⟩,yi (yi (yh ⟨w,hi,o⟩))⟩)
       have r:P e.1 e.2=false:=by by_contra k;have o:P e.1 e.2=true:=zj k;have h6:e.1=x0:=z e.1 G x0 M (E.1.2 e.1 e.2 x0 o R);subst h6;exact Z.ne (E.2 e.1 e.2 o R)
       rcases D with h|h
       . exact y5 (r.symm.trans h.1)
       . exact y5 (t.symm.trans h.1)
   . exact (qx.mp (j V)) w
 . refine yb (yb (qb
    ⟨Q ⟨b,yi ⟨qx.mpr w,c⟩⟩,?_⟩))
   intro Y;obtain⟨F,h0⟩:=qa Y;rcases (J F).2 with ⟨G,V⟩|⟨V,G⟩
   . exact w (q G)
   . have Z:e.1 < e.2:=(J b).2;have D:=(J he).2;rcases L e.1 V with ⟨hh,x0,M,N⟩|⟨hi,x0,M,R⟩
     . have t:P e.2 e.1=false:=by
        by_contra k;have o:P e.2 e.1=true:=zj k;exact h0 (Q ⟨Q ⟨b,yi ⟨qx.mpr w,c⟩⟩,yi (yh ⟨c,hh,o⟩)⟩)
       have r:P e.1 e.2=false:=by by_contra k;have o:P e.1 e.2=true:=zj k;have h5:x0=e.2:=z x0 M e.2 G (E.1.2 x0 e.1 e.2 N o);subst h5;exact Z.ne.symm (E.2 e.2 e.1 N o)
       rcases D with h|h
       . exact y5 (r.symm.trans h.1)
       . exact y5 (t.symm.trans h.1)
     . have r:P e.1 e.2=false:=by
        by_contra k;have o:P e.1 e.2=true:=zj k;exact h0 (Q ⟨Q ⟨b,yi ⟨qx.mpr w,c⟩⟩,yi (yi (yi ⟨c,hi,o⟩))⟩)
       have t:P e.2 e.1=false:=by by_contra k;have o:P e.2 e.1=true:=zj k;have h6:e.2=x0:=z e.2 G x0 M (E.1.2 e.2 e.1 x0 o R);subst h6;exact Z.ne.symm (E.2 e.2 e.1 o R)
       rcases D with h|h
       . exact y5 (r.symm.trans h.1)
       . exact y5 (t.symm.trans h.1)
 . exact yc (Q
    ⟨hf,qx.mpr w,qx.mpr c⟩)
have h9:∀p∈f,#(U p)<=(2*(n^2/10^19)+4)+(#d-i):=by
 intro p o;obtain⟨h4,hm,ho,hv⟩:=J o;have q:p.1⊆X:=q8 (q6 h4).1;have j:p.2.1⊆Xᶜ:=q8 (q6 (q6 h4).2).1;have hk:rd (d9 n) p.1 p.2.1\p.2.2⊆d:=by
  intro e he;obtain⟨b,l7⟩:=J (qa he).1;refine Q ⟨b,?_⟩;rcases l7 with ⟨w,c⟩|⟨w,c⟩
  . exact yh ⟨q w,j c⟩
  . exact yi ⟨j w,q c⟩
 have hz:i<=#(rd (d9 n) p.1 p.2.1\p.2.2):=by
  have l0:#(rd (d9 n) p.1 p.2.1)=#(p.1)*m:=by rw[rt (T.mono q j),ho]
  have l1:#(rd (d9 n) p.1 p.2.1)- #(p.2.2)<=#(rd (d9 n) p.1 p.2.1\p.2.2):=jj _ _;have l2:#Xᶜ<=n:=(zt _);have l3:n < m*10^6+10^6:=zx;have l4:g*10^9<=n:=y2 _ _;have l5:i*10^7<=4*n^2:=y2 _ _;have ht:495*n < #(p.1)*1000+1000:=by
   have:=zm (a:=495*n) (by norm_num:0 < 1000)
   linarith only[this,hm]
  have l8:i+#(p.2.2)<=#(p.1)*m:=by nlinarith only[l2,l3,l4,l5,ht,hv,hn]
  omega
 have hu:#(d\(rd (d9 n) p.1 p.2.1\p.2.2))<=#d-i:=by rw[qu hk];omega
 have ld:=H.2.1
 calc #(U p)<=#((d\(rd (d9 n) p.1 p.2.1\p.2.2))∪rc C X)+#(rc C Xᶜ):=qr _ _
  _<=#(d\(rd (d9 n) p.1 p.2.1\p.2.2))+#(rc C X)+#(rc C Xᶜ):=by
   have:=qr (d\(rd (d9 n) p.1 p.2.1\p.2.2)) (rc C X)
   omega
  _<=(2*(n^2/10^19)+4)+(#d-i):=by omega
have S:#f<=4*2^n*2^(31*(#d/rW)):=by
 have hW:=rk d rW (by norm_num) (by norm_num)
 calc #f<=#(O X×ˢXᶜ.powerset×ˢK):=qk (y9)
  _=2^#X*(2^#Xᶜ*#K):=by simp[card_product,card_powerset]
  _=2^(#X+#Xᶜ)*#K:=by rw[←z4,←yf]
  _=2^n*#K:=by rw[jm,wt]
  _<=2^n*(4*2^(31*(#d/rW))):=ye hW
  _=4*2^n*2^(31*(#d/rW)):=by ring
calc #hc<=∑p∈f,#((q1 n).filter
      λP=>q4 P/\dd P⊆U p):=
      (qk hs).trans qq
 _<=∑p∈f,n.factorial*2^#(U p):=qm λp _=>dm (U p)
 _<=∑_p∈f,n.factorial*(2^(2*(n^2/10^19)+4)*2^(#d-i)):=by apply qm;intro p o;rw[←yf];exact ye (y0 (by omega) (h9 p o))
 _=#f*(n.factorial*(2^(2*(n^2/10^19)+4)*2^(#d-i))):=by rw[qp,y7]
 _<=(4*2^n*2^(31*(#d/rW)))*(n.factorial*(2^(2*(n^2/10^19)+4)*2^(#d-i))):=yd S
 _=4*2^n*n.factorial *2^(31*(#d/rW))*2^(2*(n^2/10^19)+4)*2^(#d-i):=by ring}
def ve {n:ℕ} (P:Rel n) (A B C:l n):Prop:=Disjoint A B/\Disjoint B C/\Disjoint A C/\(∀u∈A,∀v∈A,P u v=true->u=v)/\(∀u∈B,∀v∈B,P u v=true->u=v)/\(∀u∈C,∀v∈C,P u v=true->u=v)/\(∀b∈B,∀a∈A,P b a=false)/\(∀c∈C,∀b∈B,P c b=false)/\(∀c∈C,∀a∈A,P c a=false)
def vf {n:ℕ} (P:Rel n) (A B C Z:l n):Prop:=ve P A B C/\Z=(A∪B∪C)ᶜ/\#Z<=n/100000/\49*n/100<=#B/\#B<=51*n/100/\∀z∈Z,¬ve P (insert z A) B C/\¬ve P A (insert z B) C/\¬ve P A B (insert z C)
lemma vg {n:ℕ} (_hn:10^6<=n) {P:Rel n} {A B C:l n} (m:ve P A B C) (y:#((A∪B∪C)ᶜ)<=n/100000) (i:495*n/1000<=#B) (a:#B+#((A∪B∪C)ᶜ)<=51*n/100): ∃A' B' C' Z':l n,vf P A' B' C' Z':=by
 classical
 induction hk:#((A∪B∪C)ᶜ) using Nat.strong_induction_on generalizing A B C with
 |h k ih =>
  by_cases q:∃z∈(A∪B∪C)ᶜ,ve P (insert z A) B C\/ve P A (insert z B) C\/ve P A B (insert z C)
  . obtain⟨z,t,o⟩:=q;have d:∀(U:l n),z∉U->#((insert z U)ᶜ)+1=#Uᶜ:=by
     intro U w;have r:(insert z U)ᶜ=Uᶜ.erase z:=by ext x;simp only[qx,w5,w4];tauto
     rw[r,j1 (qx.mpr w)]
    have e:z∉A∪B∪C:=qx.mp t;rcases o with b|c|p
    . have f:insert z A∪B∪C=insert z (A∪B∪C):=by
       ext x;simp only[wf,w5];tauto
      have j:#((insert z A∪B∪C)ᶜ)+1=k:=by rw[f,d _ e,hk]
      exact ih _ (by omega) b (by omega) i (by omega) rfl
    . have f:A∪insert z B∪C=insert z (A∪B∪C):=by
       ext x;simp only[wf,w5];tauto
      have j:#((A∪insert z B∪C)ᶜ)+1=k:=by rw[f,d _ e,hk]
      have u:z∉B:=λh=>e (yb (yc h));have v:#(insert z B)=#B+1:=zd u;exact ih _ (by omega) c (by omega) (by omega) (by omega) rfl
    . have f:A∪B∪insert z C=insert z (A∪B∪C):=by
       ext x;simp only[wf,w5];tauto
      have j:#((A∪B∪insert z C)ᶜ)+1=k:=by rw[f,d _ e,hk]
      exact ih _ (by omega) p (by omega) i (by omega) rfl
  . refine⟨A,B,C,(A∪B∪C)ᶜ,m,rfl,y,by omega,by omega,?_⟩
    intro z t;have g:¬(ve P (insert z A) B C\/ve P A (insert z B) C\/ve P A B (insert z C)):=λh=>q ⟨z,t,h⟩;exact⟨λh=>g (yh h),λh=>g (yi (yh h)),λh=>g (yi (yi h))⟩
lemma vh {n:ℕ} {P:Rel n} (I:q4 P) {A B C Z:l n} (hy:vf P A B C Z) {z:Fin n} (hz:z∈Z): ((∃a∈A,P z a=true)/\∀w∈A∪B∪C,P w z=false)\/((∃c∈C,P c z=true)/\∀w∈A∪B∪C,P z w=false)\/((∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false))\/((∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\(∀w∈B∪C,P w z=false)/\(∀a∈A,P z a=false)):=by{
obtain⟨hj,la,_,_,_,T⟩:=hy;obtain⟨h7,h8,h9,g,e,i,h3,h4,R⟩:=hj;have H:z∉A∪B∪C:=qx.mp (la ▸ hz);have h5:z∉A:=λh=>H (yb (yb h));have h0:z∉B:=λh=>H (yb (yc h));have h6:z∉C:=λh=>H (yc h);have l0:=(T z hz).1;have l1:=(T z hz).2.1;have l2:=(T z hz).2.2;by_cases h1:∃a∈A,P z a=true
. left
  refine⟨h1,?_⟩;obtain⟨a,r,hm⟩:=h1;intro w hw;by_contra q;have p:P w z=true:=zj q;have K:P w a=true:=I.1.2 w z a p hm;rcases qc hw with U|t
  . rcases qc U with m|f
    . have l3:w=a:=g w m a r K;subst l3;exact h5 ((I.2 w z p hm) ▸ m)
    . rw[h3 w f a r] at K;exact y5 K
  . rw[R w t a r] at K;exact y5 K
. push Not at h1;have L:∀a∈A,P z a=false:=λa x=>y6.mpr (h1 a x);by_cases h2:∃c∈C,P c z=true
  . right;left
    refine⟨h2,?_⟩;obtain⟨c,o,hn⟩:=h2;intro w hw;by_contra q;have D:P z w=true:=zj q;have M:P c w=true:=I.1.2 c z w hn D;rcases qc hw with U|t
    . rcases qc U with m|f
      . rw[R c o w m] at M;exact y5 M
      . rw[h4 c o w f] at M;exact y5 M
    . have l4:c=w:=i c o w t M;subst l4;exact h6 ((I.2 c z hn D) ▸ o)
  . push Not at h2;have N:∀c∈C,P c z=false:=λc y=>y6.mpr (h2 c y);have l5:∃w∈A∪B,P w z=true:=by
     by_contra d;push Not at d;apply l0;refine⟨disjoint_insert_left.mpr ⟨h0,h7⟩,h8,disjoint_insert_left.mpr ⟨h6,h9⟩,?_,e,i,?_,h4,?_⟩
     . intro u hu v hv k;rcases w5.mp hu with rfl|ho <;>
       rcases w5.mp hv with rfl|hq
       . rfl
       . rw[L v hq] at k;exact yj k y5
       . exact yj k (d u (yb ho))
       . exact g u ho v hq k
     . intro b j a x;rcases w5.mp x with rfl|r
       . exact y6.mpr (d b (yc j))
       . exact h3 b j a r
     . intro c y a x;rcases w5.mp x with rfl|r
       . exact N c y
       . exact R c y a r
    have l6:∃w∈B∪C,P z w=true:=by
     by_contra d;push Not at d;apply l2;refine⟨h7,disjoint_insert_right.mpr ⟨h0,h8⟩,disjoint_insert_right.mpr ⟨h5,h9⟩,g,e,?_,h3,?_,?_⟩
     . intro u hu v hv k;rcases w5.mp hu with rfl|hr <;>
       rcases w5.mp hv with rfl|hs
       . rfl
       . exact yj k (d v (yc hs))
       . rw[N u hr] at k;exact yj k y5
       . exact i u hr v hs k
     . intro c y b j;rcases w5.mp y with rfl|o
       . exact y6.mpr (d b (yb j))
       . exact h4 c o b j
     . intro c y a x;rcases w5.mp y with rfl|o
       . exact L a x
       . exact R c o a x
    have l7:(∃b∈B,P b z=true)\/(∃b∈B,P z b=true):=by
     by_contra d;push Not at d;obtain⟨lc,ld⟩:=d;apply l1;refine⟨disjoint_insert_right.mpr ⟨h5,h7⟩,disjoint_insert_left.mpr ⟨h6,h8⟩,h9,g,?_,i,?_,?_,R⟩
     . intro u hu v hv k;rcases w5.mp hu with rfl|ht <;>
       rcases w5.mp hv with rfl|hx
       . rfl
       . exact yj k (ld v hx)
       . exact yj k (lc u ht)
       . exact e u ht v hx k
     . intro b j a x;rcases w5.mp j with rfl|hf
       . exact L a x
       . exact h3 b hf a x
     . intro c y b j;rcases w5.mp j with rfl|hf
       . exact N c y
       . exact h4 c y b hf
    rcases l7 with ⟨b0,G,V⟩|⟨b0,G,W⟩
    ·
     right;right;left
     have E:∀b∈B,P z b=false:=by intro b j;by_contra q;have hk:P z b=true:=zj q;have S:b0=b:=e b0 G b j (I.1.2 b0 z b V hk);subst S;exact h0 ((I.2 b0 z V hk) ▸ G)
     have l8:∃c∈C,P z c=true:=by
      obtain⟨w,X,D⟩:=l6;rcases qc X with f|t
      . rw[E w f] at D;exact yj D y5
      . exact⟨w,t,D⟩
     refine⟨⟨b0,G,V⟩,l8,?_,N⟩;intro w Y;rcases qc Y with m|f
     . exact L w m
     . exact E w f
    ·
     right;right;right
     have F:∀b∈B,P b z=false:=by intro b j;by_contra q;have hl:P b z=true:=zj q;have S:b=b0:=e b j b0 G (I.1.2 b z b0 hl W);subst S;exact h0 ((I.2 b z hl W) ▸ j)
     have l9:∃a∈A,P a z=true:=by
      obtain⟨w,Y,p⟩:=l5;rcases qc Y with m|f
      . exact⟨w,m,p⟩
      . rw[F w f] at p;exact yj p y5
     refine⟨l9,⟨b0,G,W⟩,?_,L⟩;intro w X;rcases qc X with f|t
     . exact F w f
     . exact N w t}
open Classical in
lemma vi : ∀ε : ℝ,0 < ε->∀ᶠ n:ℕ in atTop,(#((q1 n).filter λP =>
 q4 P/\¬∃A B C Z,vf P A B C Z):ℝ)<=
 ε*(q5 n:ℝ):=by{
classical
intro ε hε;have lt:=v1;have a5:=rm 1 (10^20) (by positivity);have a6:∀ᶠ n:ℕ in atTop,10^25<=n:=jc _;have hε_small : ∀ᶠ n:ℕ in atTop,(4:ℝ)/ (2:ℝ)^(n^2/(2*10^19))<=ε:=by
 have ht:Tendsto (λn:ℕ=>(4:ℝ)/ (2:ℝ)^(n^2/(2*10^19))) atTop (nhds 0):=by
  have hm:Tendsto (λn:ℕ=>(2:ℝ)^(n^2/(2*10^19))) atTop atTop:=(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ) < 2)).comp
   (tendsto_atTop_atTop.mpr λb=>⟨(b+1)*(2*10^19),λn hn=>by
    have r:b*(2*10^19)<=n:=by linarith only[hn]
    have z:n<=n^2:=jp (by omega) n;exact (zk (by positivity)).mpr (r.trans z)⟩)
  exact tendsto_const_nhds.div_atTop hm
 exact (tendsto_order.mp ht).2 ε hε |>.mono λ_ h=>h.le
filter_upwards [lt,a5,a6,hε_small] with n ⟨𝒢,h𝒢card,h𝒢good,hUncov⟩ hnov1 hnbig hεn
let g:=n/10^9;let m:=n/10^6;let R:=(q1 n).filter λP =>
 q4 P/\¬∃A B C Z,vf P A B C Z
let l0:=(q1 n).filter λP =>
 q4 P/\¬∃p∈𝒢,dd P⊆p.1
let i (p:Finset (d8 n)× l n):=
 (q1 n).filter λP =>
  q4 P/\dd P⊆p.1/\v2 P p.2 p.2ᶜ g/\v2 P p.2ᶜ p.2 g
let d (C:Finset (d8 n)) (X:l n):=
 (q1 n).filter λP =>
  q4 P/\dd P⊆C/\¬v2 P Xᶜ X g/\
  (∃M:q0 n,#M=m/\(ry (λu v=>P u v=true) X M\/ry (λu v=>P u v=true) (v6 P X g) M\/ry (λu v=>P u v=true) (v7 P X g) M))
let f (C:Finset (d8 n)) (X:l n):=
 (q1 n).filter λP =>
  q4 P/\dd P⊆C/\¬v2 P Xᶜ X g/\
  ∃X':l n,X'⊆X/\495*n/1000<=#X'/\(∀u∈X',∀v∈X',P u v=true->u=v)/\∃L:l n,L⊆Xᶜ/\#L=m/\∀y∈L,(y∈v6 P X g/\∃x∈X',P x y=true)\/(y∈v7 P X g/\∃x∈X',P y x=true)
have w:∀(C:Finset (d8 n)) (X:l n),v0 C X->∀(P:Rel n),q4 P->dd P⊆C->¬v2 P Xᶜ X g->P∉d C X->P∉f C X->∃A B C' Z:l n,vf P A B C' Z:=by
 intro C X F P G t l4 lm av;let l1:=v6 P X g;let l2:=v7 P X g;obtain⟨MX,a2,ln,hf,l5⟩:=rz (λu v=>P u v=true) X;obtain⟨MA,a3,aw,l8,l9⟩:=rz (λu v=>P u v=true) l1;obtain⟨MC,a4,ax,la,lb⟩:=rz (λu v=>P u v=true) l2;have ah:#MX < m:=by by_contra T;obtain⟨W,e,k⟩:=wl (not_lt.mp T);apply lm;refine Q ⟨ya,G,t,l4,W,k,yh ?_⟩;exact⟨λp o=>a2.1 p (e o),λp o q hq=>a2.2 p (e o) q (e hq)⟩
 have ai:#MA < m:=by by_contra T;obtain⟨W,e,k⟩:=wl (not_lt.mp T);apply lm;refine Q ⟨ya,G,t,l4,W,k,yi (yh ?_)⟩;exact⟨λp o=>a3.1 p (e o),λp o q hq=>a3.2 p (e o) q (e hq)⟩
 have aj:#MC < m:=by by_contra T;obtain⟨W,e,k⟩:=wl (not_lt.mp T);apply lm;refine Q ⟨ya,G,t,l4,W,k,yi (yi ?_)⟩;exact⟨λp o=>a4.1 p (e o),λp o q hq=>a4.2 p (e o) q (e hq)⟩
 let VX:=MX.biUnion λp=>({p.1,p.2}:l n);let VA:=MA.biUnion λp=>({p.1,p.2}:l n);let VC:=MC.biUnion λp=>({p.1,p.2}:l n);let X':=X\VX;let Y_A':=l1\VA;let Y_C':=l2\VC;have I:X'⊆X:=w3;have h8:495*n/1000<=#X':=by have r:=j5 ln;have z:=F.2.2.1;have h3:m*10^6<=n:=y2 _ _;change #(X\VX)+#VX=#X at r;change #VX<=2*#MX at hf;dsimp only[X'];omega
 have hX'anti':∀u∈X',∀v∈X',P u v=true->u=v:=by intro u hu v hv o;by_contra K;exact l5 u hu v hv K o
 let ho:=Y_A'.filter λy=>∃x∈X',P x y=true;let hr:=Y_C'.filter λy=>∃x∈X',P y x=true;let L:=ho∪hr;have ag:#L < m:=by
  by_contra T;obtain⟨ae,Y,hl⟩:=wl (not_lt.mp T);apply av;refine Q ⟨ya,G,t,l4,X',I,h8,hX'anti',ae,?_,hl,?_⟩
  . intro y hy;rcases qc (Y hy) with H|hc
    . exact (J (qa (J H).1).1).1
    . exact (qa (qa (J hc).1).1).1
  . intro y hy;rcases qc (Y hy) with H|hc
    . obtain⟨ay,lo⟩:=J H;exact yh ⟨(qa ay).1,lo⟩
    . obtain⟨az,lo⟩:=J hc;exact yi ⟨(qa az).1,lo⟩
 let A:=Y_A' \ ho;let B:=X';let C':=Y_C' \ hr;have D:A⊆l1:=w3.trans w3;have E:C'⊆l2:=w3.trans w3;have lu:ve P A B C':=by
  have ak:Disjoint A B:=by rw[qv];intro x lp lq;exact (qx.mp (J (D lp)).1) (I lq)
  have al:Disjoint B C':=by rw[qv];intro x lq lr;exact (qx.mp (qa (E lr)).1) (I lq)
  have am:Disjoint A C':=by rw[qv];intro x lp lr;exact (qa (E lr)).2 (D lp)
  refine⟨ak,al,am,?_,hX'anti',?_,?_,?_,?_⟩
  . intro u hu v hv o;by_contra K;exact l9 u (qa hu).1 v (qa hv).1 K o
  . intro u hu v hv o;by_contra K;exact lb u (qa hu).1 v (qa hv).1 K o
  . intro b hb a H;by_contra K;have o:P b a=true:=zj K;exact (qa H).2 (Q ⟨(qa H).1,b,hb,o⟩)
  . intro c hc b hb;by_contra K;have o:P c b=true:=zj K;exact (qa hc).2 (Q ⟨(qa hc).1,b,hb,o⟩)
  . intro c hc a H;exact v9 G (D H) (E hc)
 have lc:(A∪B∪C')ᶜ⊆VX∪VA∪VC∪L:=by
  intro v hv;have hs:=qx.mp hv;by_cases ly:v∈X
  . by_cases ld:v∈VX
    . exact yb (yb (yb ld))
    . exact yj (yb (yc (qb ⟨ly,ld⟩))) hs
  . have an:v∈Xᶜ:=qx.mpr ly;by_cases lf:v∈l1
    . by_cases lg:v∈VA
      . exact yb (yb (yc lg))
      . by_cases lh:v∈ho
        . exact yc (yb lh)
        . exact yj (yb (yb
           (qb ⟨qb ⟨lf,lg⟩,lh⟩))) hs
    . have a8:v∈l2:=qb ⟨an,lf⟩;by_cases li:v∈VC
      . exact yb (yc li)
      . by_cases lj:v∈hr
        . exact yc (yc lj)
        . exact yj (yc
           (qb ⟨qb ⟨a8,li⟩,lj⟩)) hs
 have lv:#((A∪B∪C')ᶜ)<=n/100000:=by
  have hu:#(VX∪VA∪VC∪L)<=#VX+#VA+#VC+#L:=by have r:=qr (VX∪VA∪VC) L;have z:=qr (VX∪VA) VC;have h3:=qr VX VA;omega
  have b0:=(qk lc).trans hu;have ao:m*10^6<=n:=y2 _ _;have h7:7*m<=n/100000:=by
   have : 7*m*100000<=n:=by linarith only[ao]
   exact (zv).mpr this
  change #VX<=2*#MX at hf;change #VA<=2*#MA at l8;change #VC<=2*#MC at la;omega
 have a9:#B+#((A∪B∪C')ᶜ)<=51*n/100:=by have r:#B<=#X:=qk I;have z:=F.2.2.2;omega
 exact vg (by omega) lu lv h8 a9
have U:R⊆l0∪𝒢.biUnion (λp =>
 i p∪d p.1 p.2∪d p.1 p.2ᶜ∪f p.1 p.2∪f p.1 p.2ᶜ):=by
 intro P hP;obtain⟨G,h0⟩:=(J hP).2;by_cases l3:∃p∈𝒢,dd P⊆p.1
 . obtain⟨p,ls,t⟩:=l3;apply qf;refine qh ⟨p,ls,?_⟩;by_cases lz:v2 P p.2 p.2ᶜ g
   . by_cases a0:v2 P p.2ᶜ p.2 g
     . exact yb (yb (yb
        (yb (Q ⟨ya,G,t,lz,a0⟩))))
     ·
       by_cases hj:P∈d p.1 p.2
       . exact yb (yb (yb
          (yc hj)))
       . by_cases hk:P∈f p.1 p.2
         . exact yb (yc hk)
         . exact yj (w p.1 p.2 (h𝒢good p ls) P G t a0 hj hk) h0
   ·
     have hgood':v0 p.1 p.2ᶜ:=by
      have hg:=h𝒢good p ls;refine⟨hg.1,?_,?_,?_⟩
      . rw[compl_compl,add_comm];exact hg.2.1
      . rw[jl,wt];have:=hg.2.2.2;omega
      . rw[jl,wt];have:=hg.2.2.1;omega
     have hM1':¬v2 P p.2ᶜᶜ p.2ᶜ g:=by rw[compl_compl];exact lz
     by_cases hj:P∈d p.1 p.2ᶜ
     . exact yb (yb (yc hj))
     . by_cases hk:P∈f p.1 p.2ᶜ
       . exact yc hk
       . exact yj (w p.1 p.2ᶜ hgood' P G t hM1' hj hk) h0
 . exact yb (Q ⟨ya,G,l3⟩)
have j:12*2^(6*n)*n.factorial*(n^2)^m<=2^(n^2/10^20):=by
 have b1:m<=1*n*zh n:=by have r:m*10^6<=n:=y2 _ _;have z:1<=zh n:=Nat.sqrt_pos.mpr (by omega);nlinarith only[r,z]
 have h12:12<=2^(4*n):=by
  have : 4<=4*n:=by omega
  calc 12<=2^4:=by norm_num
   _<=2^(4*n):=y0 (by omega) this
 calc 12*2^(6*n)*n.factorial*(n^2)^m<=2^(4*n)*2^(6*n)*n.factorial*(n^2)^(1*n*zh n):=by gcongr;exact k6 2 n (by omega)
  _=2^(10*n)*n.factorial*(n^2)^(1*n*zh n):=by
   rw[←yf,show 4*n+6*n=10*n by ring]
  _<=2^(10*n)*n.factorial*(1*n*zh n+1)*(n^2)^(1*n*zh n):=by
   have : 1<=1*n*zh n+1:=by omega
   calc 2^(10*n)*n.factorial*(n^2)^(1*n*zh n)=2^(10*n)*n.factorial*1*(n^2)^(1*n*zh n):=by ring
    _<=_:=by gcongr
  _<=2^(n^2/10^20):=hnov1
have N:n^2/10^20+n^2/(4*10^7)+(2*(n^2/10^19)+4)+(n^2/4-n^2/10^7)<=n^2/4-2*(n^2/10^19):=by
 have H:n^2/10^7<=n^2/4:=jz (by norm_num) (by norm_num);have hb:n^2/(4*10^7)*(4*10^7)<=n^2:=y2 _ _;have hc:n^2/10^19*10^19<=n^2:=y2 _ _;have hd:n^2/10^20*10^20<=n^2:=y2 _ _;have he:n^2 < n^2/10^7*10^7+10^7:=zx;have h4:n^2/10^20+n^2/(4*10^7)+4*(n^2/10^19)+4<=n^2/10^7:=by have ap:10^20<=n^2:=ym (by norm_num) (ym hnbig (jp (by omega) n));linarith only[H,hb,hc,hd,he,ap]
 omega
have S:∀(C:Finset (d8 n)) (X:l n),v0 C X->#(i (C,X))<=2^(n^2/4-2*(n^2/10^19))/\#(d C X)<=2^(n^2/4-2*(n^2/10^19))/\#(f C X)<=2^(n^2/4-2*(n^2/10^19)):=by
 intro C X F;have hx:10^20<=n:=ym (by norm_num) hnbig;have hi:#(rd (d9 n) X Xᶜ)<=n^2/4:=by
  rw[rt k5,jl,wt];have aa:#X<=n:=(zt X);have h4:4*(#X*(n-#X))<=n^2:=by zify [aa];nlinarith only[kn (2*(#X : ℤ)- (n : ℤ))]
  omega
 have a1:31*(#(rd (d9 n) X Xᶜ)/ (4*10^8))<=n^2/(4*10^7):=by
  have r:#(rd (d9 n) X Xᶜ)/ (4*10^8)*(4*10^8)<=n^2/4:=(y2 _ _).trans hi;have z:n^2/4*4<=n^2:=y2 _ _;have h3:31*(#(rd (d9 n) X Xᶜ)/ (4*10^8))*(4*10^7)<=n^2:=by nlinarith only[r,z]
  exact (zv).mpr h3
 have aq:n^2/10^7<=(4*n^2/10^7)/ 3:=by
  have r:3*(n^2/10^7)<=4*n^2/10^7:=by
   have H:n^2/10^7*10^7<=n^2:=y2 _ _;have hb:3*(n^2/10^7)*10^7<=4*n^2:=by nlinarith only[H]
   exact (zv).mpr hb
  omega
 refine⟨?_,?_,?_⟩
 . have r:=v5 hx F;have z:3*2^(6*n)*n.factorial<=2^(n^2/10^20):=by
    calc 3*2^(6*n)*n.factorial<=12*2^(6*n)*n.factorial*(n^2)^m:=by
          have lk:1<=(n^2)^m:=k6 _ _ (by positivity)
          calc 3*2^(6*n)*n.factorial<=12*2^(6*n)*n.factorial:=by gcongr;norm_num
           _<=12*2^(6*n)*n.factorial*(n^2)^m:=zn _ lk
     _<=2^(n^2/10^20):=j
   calc #(i (C,X))<=3*2^(6*n)*n.factorial*2^(n^2/4-3*(n^2/10^19)):=r
    _<=2^(n^2/10^20)*2^(n^2/4-3*(n^2/10^19)):=yd z
    _=2^(n^2/10^20+(n^2/4-3*(n^2/10^19))):=by rw[←yf]
    _<=2^(n^2/4-2*(n^2/10^19)):=by
     apply y8;have : n^2/10^20<=n^2/10^19:=jz (by norm_num) (by norm_num);have : 3*(n^2/10^19)<=n^2/4:=by
      have H:n^2/10^19*10^19<=n^2:=y2 _ _;have hb:3*(n^2/10^19)*4<=n^2:=by nlinarith only[H]
      exact (zv).mpr hb
     omega
 . have r:=vc hx F;have z:12*2^n*n.factorial*(n^2)^m<=2^(n^2/10^20):=by
    have hm:2^n<=2^(6*n):=y8 (by omega)
    calc 12*2^n*n.factorial*(n^2)^m<=12*2^(6*n)*n.factorial*(n^2)^m:=by gcongr
     _<=2^(n^2/10^20):=j
   calc #(d C X)<=12*2^n*n.factorial*(n^2)^m *2^(31*(#(rd (d9 n) X Xᶜ)/ (4*10^8)))*2^(2*(n^2/10^19)+4)*2^(#(rd (d9 n) X Xᶜ)- (4*n^2/10^7)/ 3):=r
    _<=2^(n^2/10^20)*2^(n^2/(4*10^7))*2^(2*(n^2/10^19)+4)*2^(n^2/4-n^2/10^7):=wz
     (wz (wz z (y8 a1)) le_rfl)
     (y8 (by omega))
    _=2^(n^2/10^20+n^2/(4*10^7)+(2*(n^2/10^19)+4)+(n^2/4-n^2/10^7)):=by rw[←yf,←yf,←yf]
    _<=2^(n^2/4-2*(n^2/10^19)):=y8 N
 . have r:=vd hx F;have z:4*2^n*n.factorial<=2^(n^2/10^20):=by
    have lk:1<=(n^2)^m:=k6 _ _ (by positivity);have hm:2^n<=2^(6*n):=y8 (by omega)
    calc 4*2^n*n.factorial<=12*2^(6*n)*n.factorial*(n^2)^m:=by
          calc 4*2^n*n.factorial<=12*2^(6*n)*n.factorial:=by gcongr;norm_num
           _<=12*2^(6*n)*n.factorial*(n^2)^m:=zn _ lk
     _<=2^(n^2/10^20):=j
   calc #(f C X)<=4*2^n*n.factorial *2^(31*(#(rd (d9 n) X Xᶜ)/ (4*10^8)))*2^(2*(n^2/10^19)+4)*2^(#(rd (d9 n) X Xᶜ)- 4*n^2/10^7):=r
    _<=2^(n^2/10^20)*2^(n^2/(4*10^7))*2^(2*(n^2/10^19)+4)*2^(n^2/4-n^2/10^7):=wz
     (wz (wz z (y8 a1)) le_rfl)
     (y8 (by
      have : n^2/10^7<=4*n^2/10^7:=zb (Nat.le_mul_of_pos_left _ (by norm_num));omega))
    _=2^(n^2/10^20+n^2/(4*10^7)+(2*(n^2/10^19)+4)+(n^2/4-n^2/10^7)):=by rw[←yf,←yf,←yf]
    _<=2^(n^2/4-2*(n^2/10^19)):=y8 N
have V:#R<=4*2^(n^2/4-n^2/(2*10^19)):=by
 have ar:#(𝒢.biUnion (λp =>
  i p∪d p.1 p.2∪d p.1 p.2ᶜ∪f p.1 p.2∪f p.1 p.2ᶜ))<=
  5*#𝒢*2^(n^2/4-2*(n^2/10^19)):=by
  calc _<=∑p∈𝒢,#(i p∪d p.1 p.2∪d p.1 p.2ᶜ ∪f p.1 p.2∪f p.1 p.2ᶜ):=qq
   _<=∑_p∈𝒢,5*2^(n^2/4-2*(n^2/10^19)):=by
    apply qm;intro⟨C,X⟩ o;have h9:=h𝒢good (C,X) o;dsimp only at h9;have as:v0 C Xᶜ:=by
     refine⟨h9.1,?_,?_,?_⟩
     . rw[compl_compl,add_comm];exact h9.2.1
     . rw[jl,wt];have:=h9.2.2.2;omega
     . rw[jl,wt];have:=h9.2.2.1;omega
    have hb1:=S C X h9;have hb2:=S C Xᶜ as;dsimp only;have hu1:=qr (i (C,X)∪d C X∪d C Xᶜ∪f C X) (f C Xᶜ);have hu2:=qr (i (C,X)∪d C X∪d C Xᶜ) (f C X);have hu3:=qr (i (C,X)∪d C X) (d C Xᶜ);have hu4:=qr (i (C,X)) (d C X);omega
   _=5*#𝒢*2^(n^2/4-2*(n^2/10^19)):=by rw[qp,y7];ring
 have au:5*#𝒢*2^(n^2/4-2*(n^2/10^19))<=2^(n^2/4-n^2/(2*10^19)):=by
  have h5:5<=2^3:=by norm_num
  calc 5*#𝒢*2^(n^2/4-2*(n^2/10^19))<=2^3*2^(n^2/10^25)*2^(n^2/4-2*(n^2/10^19)):=by gcongr
   _=2^(3+n^2/10^25+(n^2/4-2*(n^2/10^19))):=by rw[←yf,←yf]
   _<=2^(n^2/4-n^2/(2*10^19)):=by
    apply y8;have H:2*(n^2/10^19)<=n^2/4:=by
     have r:n^2/10^19*10^19<=n^2:=y2 _ _;have z:2*(n^2/10^19)*4<=n^2:=by nlinarith only[r]
     exact (zv).mpr (by linarith only[z])
    have ab:n^2/10^25<=n^2/(2*10^19):=jz (by norm_num) (by norm_num);have ac:n^2/(2*10^19)*2<=n^2/10^19:=by
     have r:n^2/(2*10^19)*(2*10^19)<=n^2:=y2 _ _;have z:(n^2/(2*10^19)*2)*10^19<=n^2:=by linarith only[r]
     exact (zv).mpr (by linarith only[z])
    have ad:3<=n^2/10^19:=by have r:3*10^19<=n^2:=ym (by norm_num) (ym hnbig (jp (by norm_num) n));exact (zv).mpr r
    have h10:3+n^2/10^25+n^2/(2*10^19)<=2*(n^2/10^19):=by linarith only[ab,ac,ad]
    omega
 have hun:=(qk U).trans (qr _ _);change #l0<=2^(n^2/4-n^2/(2*10^19)) at hUncov;omega
have lx:(2:ℝ)^(n^2/4)<=(q5 n:ℝ):=by exact_mod_cast kx n
have l6:n^2/(2*10^19)<=n^2/4:=jz (by norm_num) (by positivity);have ll:(2:ℝ)^(n^2/4-n^2/(2*10^19))=(2:ℝ)^(n^2/4)/ (2:ℝ)^(n^2/(2*10^19)):=by rw[eq_div_iff (by positivity),←yf,ja l6]
calc (#R:ℝ)<=((4*2^(n^2/4-n^2/(2*10^19)):ℕ):ℝ):=by exact_mod_cast V
 _=4*(2:ℝ)^(n^2/4-n^2/(2*10^19)):=by push_cast;ring
 _=((4:ℝ)/ (2:ℝ)^(n^2/(2*10^19)))*(2:ℝ)^(n^2/4):=by rw[ll];ring
 _<=ε*(q5 n:ℝ):=kb hεn lx (by positivity) (le_of_lt hε)}
def vj {n:ℕ} (A C:l n) (M:q0 n): Finset (l n × l n):=(O A×ˢO C).filter λst=>∀a∈st.1,∀c∈st.2,(a,c)∉M
inductive _zS90|mk
def vk {n:ℕ} (A C:l n) (M:q0 n):ℕ:=#(vj A C M)
lemma vl {n:ℕ} (A C:l n): vk A C ∅=2^(#A+#C):=by
 have d:vj A C ∅=O A×ˢ(O C):=by ext ⟨S,T⟩;simp[vj]
 rw[vk,d,qn,qo,qo,yf]
lemma vm {n:ℕ} (A C:l n) {d e:q0 n} (h:d⊆e):vk A C e<=vk A C d:=by
 apply qk;intro⟨S,T⟩ i;obtain⟨f,g⟩:=J i;exact Q ⟨f,λa ha c hc hm=>g a ha c hc (h hm)⟩
def vn {n:ℕ} (A C:l n) (M M₀:q0 n):Prop:=M₀⊆M/\(∀p∈M₀,p.1∈A/\p.2∈C)/\(∀p∈M₀,∀q∈M₀,p≠q->p.1≠q.1/\p.2≠q.2)
lemma vo {n:ℕ} {A C:l n} {M f:q0 n} (R:vn A C M f): vk A C M<=3^#f*2^(#A+#C-2*#f):=by
 have U:vk A C M<=vk A C f:=vm A C R.1;suffices h2:vk A C f<=3^#f*2^(#A+#C-2*#f) from U.trans h2;obtain⟨t,e,w⟩:=R;clear U t M;induction f using Finset.induction_on generalizing A C with
 |empty =>
  rw[vl];simp
 |@insert p M' hp_not ih =>
  have y:=e p (j6 p M');let A':=A.erase p.1;let C':=C.erase p.2;have N:#A'+1=#A:=j1 y.1;have P:#C'+1=#C:=j1 y.2;have hmem':∀q∈M',q.1∈A'/\q.2∈C':=by intro q K;have z:=e q (j2 K);have V:p≠q:=λh=>hp_not (h ▸ K);have W:=w p (j6 p M') q (j2 K) V;exact⟨w4.mpr ⟨W.1.symm,z.1⟩,w4.mpr ⟨W.2.symm,z.2⟩⟩
  have hdisj':∀q₁∈M',∀q₂∈M',q₁≠q₂->q₁.1≠q₂.1/\q₁.2≠q₂.2:=λq₁ u q₂ v=>w q₁ (j2 u) q₂ (j2 v);have X:=ih hmem' hdisj';let D:l n × l n->Fin 3 × (l n × l n):=λst =>
   let Y:Fin 3:=if p.1∈st.1 then ⟨1,by omega⟩ else if p.2∈st.2 then ⟨2,by omega⟩ else ⟨0,by omega⟩
   (Y,(st.1.erase p.1,st.2.erase p.2))
  have E:∀st∈vj A C (insert p M'),D st∈(yo:Finset (Fin 3))×ˢvj A' C' M':=by
   intro⟨S,T⟩ h3;obtain⟨h4,L⟩:=J h3;obtain⟨h5,h6⟩:=q6 h4;refine q7 ⟨ya,Q ⟨?_,?_⟩⟩
   . exact q7
      ⟨q9 (erase_subset_erase p.1 (q8 h5)),q9 (erase_subset_erase p.2 (q8 h6))⟩
   . intro a ha c hc h7;exact L a (mem_of_mem_erase ha) c (mem_of_mem_erase hc)
      (j2 h7)
  have I:Set.InjOn D ↑(vj A C (insert p M')):=by
   intro⟨k,m⟩ u ⟨i,o⟩ v H;have Z:¬(p.1∈k/\p.2∈m):=λ⟨a,b⟩=>
    (J u).2 p.1 a p.2 b (j6 p M')
   have h0:¬(p.1∈i/\p.2∈o):=λ⟨a,b⟩=>
    (J v).2 p.1 a p.2 b (j6 p M')
   simp only[D,yx] at H;obtain⟨g,hS,hT⟩:=H;have j:p.1∈k<->p.1∈i:=by
    by_cases a:p.1∈k<;>by_cases b:p.1∈i
    . exact⟨λ_=>b,λ_=>a⟩
    . simp only[a,b,↓reduceIte] at g;by_cases d:p.2∈o<;>simp only[d,↓reduceIte,yy] at g<;>omega
    . simp only[a,b,↓reduceIte] at g;by_cases c:p.2∈m<;>simp only[c,↓reduceIte,yy] at g<;>omega
    . exact⟨λh=>yj h a,λh=>yj h b⟩
   have F:p.2∈m<->p.2∈o:=by
    by_cases a:p.1∈k
    . have b:p.1∈i:=j.mp a;exact⟨λh=>yj ⟨a,h⟩ Z,λh=>yj ⟨b,h⟩ h0⟩
    . have b:p.1∉i:=λh=>a (j.mpr h);by_cases c:p.2∈m<;>by_cases d:p.2∈o
      . exact⟨λ_=>d,λ_=>c⟩
      . simp only[a,b,c,d,↓reduceIte,yy] at g;omega
      . simp only[a,b,c,d,↓reduceIte,yy] at g;omega
      . exact⟨λh=>yj h c,λh=>yj h d⟩
   ext x
   . by_cases r:x=p.1
     . subst r;exact j
     . have e:=yw.mp hS x;simp only[w4] at e;exact⟨λh=>(e.mp ⟨r,h⟩).2,λh=>(e.mpr ⟨r,h⟩).2⟩
   . by_cases r:x=p.2
     . subst r;exact F
     . have e:=yw.mp hT x;simp only[w4] at e;exact⟨λh=>(e.mp ⟨r,h⟩).2,λh=>(e.mpr ⟨r,h⟩).2⟩
  have G:vk A C (insert p M')<=3*vk A' C' M':=by
   calc vk A C (insert p M')<=#((yo:Finset (Fin 3))×ˢvj A' C' M'):=qy D E I
    _=3*vk A' C' M':=by simp[vk,card_product]
  rw[zd hp_not,pow_succ'];have t:#A+#C-2*(#M'+1)=#A'+#C' - 2*#M':=by omega
  rw[t]
  calc vk A C (insert p M')<=3*vk A' C' M':=G
   _<=3*(3^#M'*2^(#A'+#C' - 2*#M')):=wy 3 X
   _=3*3^#M'*2^(#A'+#C' - 2*#M'):=by ring
lemma vp {n:ℕ} {A C:l n} {M:q0 n} {f:ℕ} (D:M⊆A×ˢC) (N:∀a∈A,#(C.filter λc=>(a,c)∈M)<=f) (P:∀c∈C,#(A.filter λa=>(a,c)∈M)<=f): ∃d:q0 n,vn A C M d/\#M<=2*f*#d/\(M.Nonempty->1<=#d):=by{
classical
let u:=(O M).filter λd=>vn A C M d;have I:u.Nonempty:=by refine⟨∅,Q ⟨q9 (w1 _),?_⟩⟩;exact⟨w1 _,λ_ h=>yj h (w0 _),λ_ h=>yj h (w0 _)⟩
obtain⟨d,m,g⟩:=je u Finset.card I;have r:=(J m).2;have E:M⊆(d.image Prod.fst).biUnion (λa=>(C.filter λc=>(a,c)∈M).image (λc=>(a,c)))∪(d.image Prod.snd).biUnion (λc=>(A.filter λa=>(a,c)∈M).image (λa=>(a,c))):=by
 intro⟨a,c⟩ j;have z:=(q6 (D j)).1;have b:=(q6 (D j)).2;by_cases t:a∈d.image Prod.fst
 . apply qe;exact qh ⟨a,t,qj ⟨c,Q ⟨b,j⟩,rfl⟩⟩
 . by_cases v:c∈d.image Prod.snd
   . apply qf;exact qh ⟨c,v,qj ⟨a,Q ⟨z,j⟩,rfl⟩⟩
   ·
     exfalso;have x:(a,c)∉d:=λh=>t (qj ⟨(a,c),h,rfl⟩);have hm':vn A C M (insert (a,c) d):=by
      refine⟨insert_subset j r.1,?_,?_⟩
      . intro p i;rcases w5.mp i with rfl|k
        . exact⟨z,b⟩
        . exact r.2.1 p k
      . intro p i q G o;rcases w5.mp i with rfl|k <;>
        rcases w5.mp G with rfl|w
        . exact yj rfl o
        . exact⟨λh=>t (qj ⟨q,w,h.symm⟩),
           λh=>v (qj ⟨q,w,h.symm⟩)⟩
        . exact⟨λh=>t (qj ⟨p,k,h⟩),
           λh=>v (qj ⟨p,k,h⟩)⟩
        . exact r.2.2 p k q w o
     have K:=g (insert (a,c) d) (Q ⟨q9 hm'.1,hm'⟩);rw[zd x] at K;omega
have y:#M<=2*f*#d:=by
 have F:#((d.image Prod.fst).biUnion (λa=>(C.filter λc=>(a,c)∈M).image (λc=>(a,c))))<=#d*f:=by
  calc _<=∑a∈d.image Prod.fst,#((C.filter λc=>(a,c)∈M).image (λc=>(a,c))):=qq
   _<=∑_a∈d.image Prod.fst,f:=qm λa t=>by
    obtain⟨p,i,rfl⟩:=qi t;exact j7.trans (N p.1 (r.2.1 p i).1)
   _=#(d.image Prod.fst)*f:=by rw[qp,y7]
   _<=#d*f:=wx f j7
 have R:#((d.image Prod.snd).biUnion (λc=>(A.filter λa=>(a,c)∈M).image (λa=>(a,c))))<=#d*f:=by
  calc _<=∑c∈d.image Prod.snd,#((A.filter λa=>(a,c)∈M).image (λa=>(a,c))):=qq
   _<=∑_c∈d.image Prod.snd,f:=qm λc v=>by
    obtain⟨p,i,rfl⟩:=qi v;exact j7.trans (P p.2 (r.2.1 p i).2)
   _=#(d.image Prod.snd)*f:=by rw[qp,y7]
   _<=#d*f:=wx f j7
 have S:=(qk E).trans (qr _ _);linarith only[S,F,R]
refine⟨d,r,y,?_⟩;intro⟨e,H⟩;by_contra T;have L:d=∅:=jy.mp (by omega);have F:=g {e} (Q ⟨q9 (singleton_subset_iff.mpr H),⟨singleton_subset_iff.mpr H,λp i=>by
 rw[w6.mp i];exact q6 (D H),
 λp i q G o=>yj ((w6.mp i).trans (w6.mp G).symm) o⟩⟩)
rw[L,card_empty,card_singleton] at F;omega}
def vq {n:ℕ} (A B C:l n) (G_AB G_BC:q0 n):q0 n:=(A×ˢC).filter λp=>∀b∈B,¬((p.1,b)∈G_AB/\(b,p.2)∈G_BC)
lemma vr {n:ℕ} (A B C:l n): ∑M∈(O (A×ˢC)),(vk A C M)^#B =∑e∈(O (A×ˢB)),∑i∈(O (B×ˢC)),2^#(vq A B C e i):=by{
classical
let m:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 ∀a∈A,∀b∈B,∀c∈C,(a,b)∈t.1->(b,c)∈t.2.1->(a,c)∉t.2.2
have W:#m=∑M∈(O (A×ˢC)),(vk A C M)^#B:=by
 rw[j0,←qz (g:=λt=>t.2.2)
  (t:=(O (A×ˢC)))
  (λt y=>(q6 (q6 (J y).1).2).2)]
 apply wj rfl;intro M x;rw[qp,y7,mul_one];let h8:=m.filter λt=>t.2.2=M;let X:(q0 n × q0 n × q0 n)->
  ({b:Fin n // b∈B}->l n × l n):=λt b =>
  (A.filter λa=>(a,b.1)∈t.1,C.filter λc=>(b.1,c)∈t.2.1)
 let w:Finset ({b:Fin n // b∈B}->l n × l n):=
  wu λ_=>vj A C M
 have D:#h8=#w:=by
  refine card_bij (λt _=>X t) ?_ ?_ ?_
  . intro⟨e,i,M'⟩ y;obtain⟨K,rfl⟩:=J y;obtain⟨S,o⟩:=J K;rw[wv];intro⟨b,d⟩;refine Q ⟨q7
     ⟨q9 (y9),q9 (y9)⟩,?_⟩
    intro a u c v;exact o a (J u).1 b d c (J v).1
     (J u).2 (J v).2
  . intro⟨G1,H1,M1⟩ h1 ⟨G2,H2,M2⟩ h2 r;obtain⟨T,rfl⟩:=J h1;obtain⟨U,rfl⟩:=J h2;have E:G1⊆A×ˢB:=q8 (q6 (J T).1).1;have F:H1⊆B×ˢC:=q8 (q6 (q6 (J T).1).2).1;have G:G2⊆A×ˢB:=q8 (q6 (J U).1).1;have H:H2⊆B×ˢC:=q8 (q6 (q6 (J U).1).2).1;have Y:G1=G2:=by
     ext ⟨a,b⟩;constructor<;>intro j
     . obtain⟨u,d⟩:=q6 (E j);have q:=yk Prod.fst (yl r ⟨b,d⟩)
       have:=(yw.mp q a).mp (Q ⟨u,j⟩)
       exact (J this).2
     . obtain⟨u,d⟩:=q6 (G j);have q:=yk Prod.fst (yl r ⟨b,d⟩)
       have:=(yw.mp q a).mpr (Q ⟨u,j⟩)
       exact (J this).2
    have Z:H1=H2:=by
     ext ⟨b,c⟩;constructor<;>intro k
     . obtain⟨d,v⟩:=q6 (F k);have q:=yk Prod.snd (yl r ⟨b,d⟩)
       have:=(yw.mp q c).mp (Q ⟨v,k⟩)
       exact (J this).2
     . obtain⟨d,v⟩:=q6 (H k);have q:=yk Prod.snd (yl r ⟨b,d⟩)
       have:=(yw.mp q c).mpr (Q ⟨v,k⟩)
       exact (J this).2
    rw[Y,Z]
  . intro f hf;rw[wv] at hf;let e:=(A×ˢB).filter λp=>if d:p.2∈B then p.1∈(f ⟨p.2,d⟩).1 else False;let i:=(B×ˢC).filter λp=>if d:p.1∈B then p.2∈(f ⟨p.1,d⟩).2 else False;refine⟨(e,i,M),?_,?_⟩
    . refine Q ⟨Q ⟨q7
       ⟨q9 (y9),q7 ⟨q9 (y9),x⟩⟩,?_⟩,rfl⟩
      intro a u b d c v j k;have ha':a∈(f ⟨b,d⟩).1:=by
       have:=(J j).2;simp only[dif_pos d] at this;exact this
      have hc':c∈(f ⟨b,d⟩).2:=by
       have:=(J k).2;simp only[dif_pos d] at this;exact this
      exact (J (hf ⟨b,d⟩)).2 a ha' c hc'
    . funext ⟨b,d⟩
      have I:=(J (hf ⟨b,d⟩)).1;have L:(f ⟨b,d⟩).1⊆A:=q8 (q6 I).1;have N:(f ⟨b,d⟩).2⊆C:=q8 (q6 I).2;ext a
      . simp only[X,e,wa,wb,dif_pos d];exact⟨λ⟨_,_,h⟩=>h,λh=>⟨L h,⟨L h,d⟩,h⟩⟩
      . simp only[X,i,wa,wb,dif_pos d];exact⟨λ⟨_,_,h⟩=>h,λh=>⟨N h,⟨d,N h⟩,h⟩⟩
 dsimp only[w] at D;rw[D,ww,prod_const,wq,zl B,vk]
have h0:#m=∑e∈(O (A×ˢB)),∑i∈(O (B×ˢC)),2^#(vq A B C e i):=by
 rw[j0,←qz
  (g:=λt=>(t.1,t.2.1))
  (t:=(O (A×ˢB))×ˢ(O (B×ˢC)))
  (λt y=>q7
   ⟨(q6 (J y).1).1,(q6 (q6 (J y).1).2).1⟩),
  sum_product]
 apply wj rfl;intro e h6;apply wj rfl;intro i h7;rw[qp,y7,mul_one,←qo];refine card_bij (λt _=>t.2.2) ?_ ?_ ?_
 . intro⟨G',H',M⟩ y;obtain⟨K,V⟩:=J y;simp only[yx] at V;obtain⟨rfl,rfl⟩:=V;obtain⟨S,o⟩:=J K;have x:M⊆A×ˢC:=q8 (q6 (q6 S).2).2;rw[wc];intro⟨a,c⟩ z;obtain⟨u,v⟩:=q6 (x z);exact Q ⟨x z,λb d ⟨j,k⟩=>o a u b d c v j k z⟩
 . intro⟨G1,H1,M1⟩ h1 ⟨G2,H2,M2⟩ h2 r;have P:=(J h1).2;have R:=(J h2).2;simp only[yx] at P R;rcases P with ⟨E,F⟩
   rcases R with ⟨G,H⟩
   dsimp only at r;rw[E,F,G,H,r]
 . intro M x;rw[wc] at x;refine⟨(e,i,M),?_,rfl⟩;refine Q ⟨Q ⟨q7
    ⟨h6,q7 ⟨h7,q9 (x.trans (y9))⟩⟩,
    ?_⟩,rfl⟩
   intro a _ b d c _ j k z;exact (J (x z)).2 b d ⟨j,k⟩
exact W.symm.trans h0}
structure vs (n:ℕ) where
 A:l n
 C:l n
 FA:l n
 FC:l n
def vt {n:ℕ} (M:q0 n) (C:l n) (a:Fin n):ℕ:=#(C.filter λc=>(a,c)∈M)
def vu {n:ℕ} (M:q0 n) (A:l n) (c:Fin n):ℕ:=#(A.filter λa=>(a,c)∈M)
noncomputable def vv {n:ℕ} (M:q0 n) (D:ℕ) (oracleA oracleC:l n) (st:vs n):vs n:=if hA:∃a∈st.A,D<=vt M st.C a then
 let a:=Classical.choose hA
 if a∈oracleA then vv M D oracleA oracleC
  ⟨st.A.erase a,st.C\(st.C.filter λc=>(a,c)∈M),insert a st.FA,st.FC⟩
 else vv M D oracleA oracleC ⟨st.A.erase a,st.C,st.FA,st.FC⟩
 else if hC:∃c∈st.C,D<=vu M st.A c then
  let c:=Classical.choose hC
  if c∈oracleC then vv M D oracleA oracleC
   ⟨st.A\(st.A.filter λa=>(a,c)∈M),st.C.erase c,st.FA,insert c st.FC⟩
  else vv M D oracleA oracleC ⟨st.A,st.C.erase c,st.FA,st.FC⟩
 else st
termination_by #(st.A)+#(st.C)
decreasing_by
 · have h1:=zz (zg hA).1
   have h2:#(st.C\(st.C.filter λc=>(Classical.choose hA,c)∈M))<=#(st.C):=qk w3
   omega
 · have h1:=zz (zg hA).1
   omega
 · have h1:=zz (zg hC).1
   have h2:#(st.A\(st.A.filter λa=>(a,Classical.choose hC)∈M))<=#(st.A):=qk w3
   omega
 · have h1:=zz (zg hC).1
   omega
structure vw {n:ℕ} (A₀ C₀:l n) (M:q0 n) (D:ℕ) (S T:l n) (st:vs n):Prop where
 A_sub:st.A⊆A₀
 C_sub:st.C⊆C₀
 FA_sub:st.FA⊆S
 FC_sub:st.FC⊆T
 disjA:Disjoint st.FA st.A
 disjC:Disjoint st.FC st.C
 covS:S⊆st.A∪st.FA
 covT:T⊆st.C∪st.FC
 drop:(#(st.FA)+#(st.FC))*(D+1)<=(#A₀+#C₀)- (#(st.A)+#(st.C))
lemma vx {n:ℕ} (M:q0 n) (D:ℕ) (oA oC:l n) (st:vs n): st.FA⊆(vv M D oA oC st).FA/\st.FC⊆(vv M D oA oC st).FC:=by
 induction hk:#(st.A)+#(st.C) using Nat.strong_induction_on generalizing st with
 |h k ih =>
  unfold vv;by_cases g:∃a∈st.A,D<=vt M st.C a
  . simp only[dif_pos g];have j:Classical.choose g∈st.A:=(zg g).1;by_cases e:Classical.choose g∈oA
    . simp only[if_pos e];let st':vs n:=⟨st.A.erase (Classical.choose g),
       st.C\(st.C.filter λc=>(Classical.choose g,c)∈M),
       insert (Classical.choose g) st.FA,st.FC⟩
      have d:#(st'.A)+#(st'.C) < k:=by have o:=zz j;have q:#(st'.C)<=#(st.C):=qk w3;dsimp only[st'] at q ⊢;omega
      have f:=ih _ d st' rfl;exact⟨(jv _ _).trans f.1,f.2⟩
    . simp only[if_neg e];let st':vs n:=⟨st.A.erase (Classical.choose g),st.C,st.FA,st.FC⟩;have d:#(st'.A)+#(st'.C) < k:=by
       have o:=zz j;dsimp only[st'];omega
      exact ih _ d st' rfl
  . simp only[dif_neg g];by_cases i:∃c∈st.C,D<=vu M st.A c
    . simp only[dif_pos i];have m:Classical.choose i∈st.C:=(zg i).1;by_cases e:Classical.choose i∈oC
      . simp only[if_pos e];let st':vs n:=⟨st.A\(st.A.filter λa=>(a,Classical.choose i)∈M),
         st.C.erase (Classical.choose i),st.FA,insert (Classical.choose i) st.FC⟩
        have d:#(st'.A)+#(st'.C) < k:=by have o:=zz m;have q:#(st'.A)<=#(st.A):=qk w3;dsimp only[st'] at q ⊢;omega
        have f:=ih _ d st' rfl;exact⟨f.1,(jv _ _).trans f.2⟩
      . simp only[if_neg e];let st':vs n:=⟨st.A,st.C.erase (Classical.choose i),st.FA,st.FC⟩;have d:#(st'.A)+#(st'.C) < k:=by
         have o:=zz m;dsimp only[st'];omega
        exact ih _ d st' rfl
    . simp only[dif_neg i];exact⟨j8 _,j8 _⟩
lemma vy {n:ℕ} {e f:l n} {M:q0 n} (D:ℕ) {S T:l n} (U:∀a∈S,∀c∈T,(a,c)∉M) (st:vs n) (d:vw e f M D S T st):
 let res:=vv M D S T st
 vw e f M D S T res/\
 (∀a∈res.A,vt M res.C a < D)/\
 (∀c∈res.C,vu M res.A c < D)/\
 vv M D res.FA res.FC st=res:=by
 induction hk:#(st.A)+#(st.C) using Nat.strong_induction_on generalizing st with
 |h k ih =>
  dsimp only;rw[vv];by_cases g:∃a∈st.A,D<=vt M st.C a
  . simp only[dif_pos g];let a:=Classical.choose g;have V:a∈st.A:=(zg g).1;have h5:D<=vt M st.C a:=(zg g).2;by_cases t:a∈S
    . have haS':Classical.choose g∈S:=t;simp only[if_pos haS'];let N:=st.C.filter λc=>(a,c)∈M;let st':vs n:=⟨st.A.erase a,st.C\N,insert a st.FA,st.FC⟩;have v:N⊆st.C:=y9;have j:#(st'.A)+1=#(st.A):=j1 V;have m:#(st'.C)+#N=#(st.C):=j5 v;have i:#(st'.A)+#(st'.C) < k:=by omega
      have hinv':vw e f M D S T st':=by
       refine⟨(erase_subset _ _).trans d.A_sub,w3.trans d.C_sub,insert_subset t d.FA_sub,d.FC_sub,disjoint_insert_left.mpr ⟨notMem_erase a st.A,d.disjA.mono_right (erase_subset _ _)⟩,d.disjC.mono_right w3,?_,?_,?_⟩
       . intro x H;rcases qc (d.covS H) with z|b
         . by_cases h8:x=a
           . exact yc (w5.mpr (yh h8))
           . exact yb (w4.mpr ⟨h8,z⟩)
         . exact yc (j2 b)
       . intro y I;rcases qc (d.covT I) with p|E
         . exact yb (qb ⟨p,λh =>
            U a t y I (J h).2⟩)
         . exact yc E
       . dsimp only[st'];have W:a∉st.FA:=zp.mp d.disjA V;rw[zd W];have F:#(st.A)<=#e:=qk d.A_sub;have G:#(st.C)<=#f:=qk d.C_sub;have w:=d.drop;have h6:D<=#N:=h5;have o:(#(st.FA)+1+#(st.FC))*(D+1)=(#(st.FA)+#(st.FC))*(D+1)+(D+1):=by ring
         rw[o];dsimp only[st'] at j m;omega
      obtain⟨o,K,L,r⟩:=ih _ i st' hinv' rfl;refine⟨o,K,L,?_⟩;have X:Classical.choose g∈(vv M D S T st').FA:=(vx M D S T st').1 (j6 a st.FA)
      conv_lhs=>unfold vv
      simp only[dif_pos g];dsimp only[st',N,a] at X r ⊢;simp only[if_pos X];exact r
    . have haS':Classical.choose g∉S:=t;simp only[if_neg haS'];let st':vs n:=⟨st.A.erase a,st.C,st.FA,st.FC⟩;have j:#(st'.A)+1=#(st.A):=j1 V;have i:#(st'.A)+#(st'.C) < k:=by dsimp only[st'] at j ⊢;omega
      have hinv':vw e f M D S T st':=by
       refine⟨(erase_subset _ _).trans d.A_sub,d.C_sub,d.FA_sub,d.FC_sub,d.disjA.mono_right (erase_subset _ _),d.disjC,?_,d.covT,?_⟩
       . intro x H;rcases qc (d.covS H) with z|b
         . exact yb (w4.mpr ⟨λh=>t (h ▸ H),z⟩)
         . exact yc b
       . dsimp only[st'] at j ⊢;have F:#(st.A)<=#e:=qk d.A_sub;have G:#(st.C)<=#f:=qk d.C_sub;have w:=d.drop;omega
      obtain⟨o,K,L,r⟩:=ih _ i st' hinv' rfl;refine⟨o,K,L,?_⟩;have P:Classical.choose g∉(vv M D S T st').FA:=λhm=>t (o.FA_sub hm)
      conv_lhs=>unfold vv
      simp only[dif_pos g];dsimp only[st',a] at P r ⊢;simp only[if_neg P];exact r
  . simp only[dif_neg g];by_cases q:∃c∈st.C,D<=vu M st.A c
    . simp only[dif_pos q];let c:=Classical.choose q;have Y:c∈st.C:=(zg q).1;have h7:D<=vu M st.A c:=(zg q).2;by_cases u:c∈T
      . have hcT':Classical.choose q∈T:=u;simp only[if_pos hcT'];let N:=st.A.filter λa=>(a,c)∈M;let st':vs n:=⟨st.A\N,st.C.erase c,st.FA,insert c st.FC⟩;have v:N⊆st.A:=y9;have m:#(st'.C)+1=#(st.C):=j1 Y;have j:#(st'.A)+#N=#(st.A):=j5 v;have i:#(st'.A)+#(st'.C) < k:=by omega
        have hinv':vw e f M D S T st':=by
         refine⟨w3.trans d.A_sub,(erase_subset _ _).trans d.C_sub,d.FA_sub,insert_subset u d.FC_sub,d.disjA.mono_right w3,disjoint_insert_left.mpr ⟨notMem_erase c st.C,d.disjC.mono_right (erase_subset _ _)⟩,?_,?_,?_⟩
         . intro x H;rcases qc (d.covS H) with z|b
           . exact yb (qb ⟨z,λh =>
              U x H c u (J h).2⟩)
           . exact yc b
         . intro y I;rcases qc (d.covT I) with p|E
           . by_cases h9:y=c
             . exact yc (w5.mpr (yh h9))
             . exact yb (w4.mpr ⟨h9,p⟩)
           . exact yc (j2 E)
         . dsimp only[st'];have Z:c∉st.FC:=zp.mp d.disjC Y;rw[zd Z];have F:#(st.A)<=#e:=qk d.A_sub;have G:#(st.C)<=#f:=qk d.C_sub;have w:=d.drop;have h6:D<=#N:=h7;have o:(#(st.FA)+(#(st.FC)+1))*(D+1)=(#(st.FA)+#(st.FC))*(D+1)+(D+1):=by ring
           rw[o];dsimp only[st'] at j m;omega
        obtain⟨o,K,L,r⟩:=ih _ i st' hinv' rfl;refine⟨o,K,L,?_⟩;have h0:Classical.choose q∈(vv M D S T st').FC:=(vx M D S T st').2 (j6 c st.FC)
        conv_lhs=>unfold vv
        simp only[dif_neg g,dif_pos q];dsimp only[st',N,c] at h0 r ⊢;simp only[if_pos h0];exact r
      . have hcT':Classical.choose q∉T:=u;simp only[if_neg hcT'];let st':vs n:=⟨st.A,st.C.erase c,st.FA,st.FC⟩;have m:#(st'.C)+1=#(st.C):=j1 Y;have i:#(st'.A)+#(st'.C) < k:=by dsimp only[st'] at m ⊢;omega
        have hinv':vw e f M D S T st':=by
         refine⟨d.A_sub,(erase_subset _ _).trans d.C_sub,d.FA_sub,d.FC_sub,d.disjA,d.disjC.mono_right (erase_subset _ _),d.covS,?_,?_⟩
         . intro y I;rcases qc (d.covT I) with p|E
           . exact yb (w4.mpr ⟨λh=>u (h ▸ I),p⟩)
           . exact yc E
         . dsimp only[st'] at m ⊢;have F:#(st.A)<=#e:=qk d.A_sub;have G:#(st.C)<=#f:=qk d.C_sub;have w:=d.drop;omega
        obtain⟨o,K,L,r⟩:=ih _ i st' hinv' rfl;refine⟨o,K,L,?_⟩;have R:Classical.choose q∉(vv M D S T st').FC:=λhm=>u (o.FC_sub hm)
        conv_lhs=>unfold vv
        simp only[dif_neg g,dif_pos q];dsimp only[st',c] at R r ⊢;simp only[if_neg R];exact r
    . simp only[dif_neg q];refine⟨d,λa ha=>yn λhd=>g ⟨a,ha,hd⟩,λc hc=>yn λhd=>q ⟨c,hc,hd⟩,?_⟩
      conv_lhs=>unfold vv
      simp only[dif_neg g,dif_neg q]
lemma vz {n:ℕ} (A C:l n) (M:q0 n) (D:ℕ) (X:0 < D):
 let m:=#A+#C
 let K:=m/D
 ∃ℱ : Finset (l n × l n × l n × l n),#ℱ<=(K+1)^2*(m+1)^K/\(∀q∈ℱ,q.1⊆A/\q.2.1⊆C/\q.2.2.1⊆A/\q.2.2.2⊆C/\#(q.1)+#(q.2.1)<=K/\(∀a∈q.2.2.1,vt M q.2.2.2 a < D)/\(∀c∈q.2.2.2,vu M q.2.2.1 c < D))/\(∀st∈vj A C M,∃q∈ℱ,q.1⊆st.1/\st.1⊆q.2.2.1∪q.1/\q.2.1⊆st.2/\st.2⊆q.2.2.2∪q.2.1):=by{
classical
intro m K;let g:vs n:=⟨A,C,∅,∅⟩;let f:=(O A×ˢO C).filter λp=>#(p.1)+#(p.2)<=K;let t (p:l n × l n):
 l n × l n × l n × l n:=
 let e:=vv M D p.1 p.2 g
 (p.1,p.2,e.A,e.C)
let ℱ:=(f.image t).filter λq =>
 q.1⊆A/\q.2.1⊆C/\q.2.2.1⊆A/\q.2.2.2⊆C/\
 #(q.1)+#(q.2.1)<=K/\
 (∀a∈q.2.2.1,vt M q.2.2.2 a < D)/\
 (∀c∈q.2.2.2,vu M q.2.2.1 c < D)
have o:#f<=(K+1)^2*(m+1)^K:=by
 have P:f⊆((yp (K+1))×ˢ(yp (K+1))).biUnion λij =>
  if ij.1+ij.2<=K then A.powersetCard ij.1×ˢC.powersetCard ij.2 else ∅:=by
  intro⟨FA,FC⟩ Z;obtain⟨U,L⟩:=J Z;dsimp only at L;obtain⟨hA,hC⟩:=q6 U;refine qh ⟨(#FA,#FC),q7 ⟨w7.mpr (by omega),w7.mpr (by omega)⟩,?_⟩;simp only[if_pos L,wb,w8,and_true];exact⟨q8 hA,q8 hC⟩
 calc #f<=∑ij∈yp (K+1)×ˢyp (K+1),#(if ij.1+ij.2<=K then A.powersetCard ij.1×ˢC.powersetCard ij.2 else ∅):=(qk P).trans qq
  _<=∑_ij∈yp (K+1)×ˢyp (K+1),(m+1)^K:=by
   apply qm;intro⟨i,j⟩ _;split_ifs with hij
   . rw[qn,wp,wp];have I:∀N r:ℕ,N.choose r<=(N+1)^r:=λN r=>by
      have b:N.choose r*r.factorial=N.descFactorial r:=(Nat.mul_comm _ _).trans (zq _ _).symm
      calc N.choose r<=N.choose r*r.factorial:=zn _ (jq r)
       _=N.descFactorial r:=b
       _<=N^r:=jb _ _
       _<=(N+1)^r:=y1 (y4 N) r
     calc (#A).choose i*(#C).choose j<=(#A+1)^i*(#C+1)^j:=wz (I _ _) (I _ _)
      _<=(m+1)^i*(m+1)^j:=wz (y1 (by omega) i) (y1 (by omega) j)
      _=(m+1)^(i+j):=by rw[←yf]
      _<=(m+1)^K:=y0 (by omega) hij
   . simp
  _=(K+1)^2*(m+1)^K:=by rw[qp,qn,wr,y7,sq]
refine⟨ℱ,(qk (y9)).trans (j7.trans o),λq hq=>(J hq).2,?_⟩;intro⟨S,T⟩ V;obtain⟨W,R⟩:=J V;obtain⟨x,y⟩:=q6 W;have E:vw A C M D S T g:=⟨j8 _,j8 _,w1 _,w1 _,disjoint_empty_left _,disjoint_empty_left _,(q8 x).trans wm,(q8 y).trans wm,by simp[g]⟩
obtain⟨d,G,H,z⟩:=vy D R g E;let e:=vv M D S T g;have k:#(e.FA)+#(e.FC)<=K:=by
 have F:=d.drop;have Y:(#(e.FA)+#(e.FC))*D<=m:=by
  calc (#(e.FA)+#(e.FC))*D<=(#(e.FA)+#(e.FC))*(D+1):=ye (y4 D)
   _<=m-(#(e.A)+#(e.C)):=F
   _<=m:=yz _ _
 exact (zk X).mpr Y
have u:(e.FA,e.FC)∈f:=Q
 ⟨q7 ⟨q9 (d.FA_sub.trans (q8 x)),q9 (d.FC_sub.trans (q8 y))⟩,k⟩
have v:t (e.FA,e.FC)=(e.FA,e.FC,e.A,e.C):=by simp only[t,e,z]
have w:(e.FA,e.FC,e.A,e.C)∈ℱ:=by refine Q ⟨v ▸ ze t u,d.FA_sub.trans (q8 x),d.FC_sub.trans (q8 y),d.A_sub,d.C_sub,k,G,H⟩
exact⟨(e.FA,e.FC,e.A,e.C),w,d.FA_sub,d.covS,d.FC_sub,d.covT⟩}
lemma o0 {n:ℕ} (A C:l n) (M:q0 n) (D:ℕ) (E:0 < D):
 let m:=#A+#C
 let K:=m/D
 ∃A₀ C₀:l n,A₀⊆A/\C₀⊆C/\(∀a∈A₀,vt M C₀ a < D)/\(∀c∈C₀,vu M A₀ c < D)/\#(M∩(A₀×ˢC₀))<=#A₀*D/\vk A C M<=(K+1)^2*(m+1)^K*2^(#A₀+#C₀):=by{
classical
intro m K;obtain⟨ℱ,hℱcard,hℱspec,hℱcov⟩:=vz A C M D E;by_cases hℱne : ℱ.Nonempty
. obtain⟨qstar,k,o⟩:=je ℱ (λq=>#(q.2.2.1)+#(q.2.2.2)) hℱne;have d:=hℱspec qstar k;have e:vk A C M<=∑q∈ℱ,2^(#(q.2.2.1)+#(q.2.2.2)):=by
   have f:vj A C M⊆ℱ.biUnion (λq =>
    (q.2.2.1.powerset×ˢq.2.2.2.powerset).image λp=>(p.1∪q.1,p.2∪q.2.1)):=by
    intro⟨S,T⟩ v;obtain⟨q,j,G,H,I,L⟩:=hℱcov (S,T) v;refine qh ⟨q,j,qj
     ⟨(S∩q.2.2.1,T∩q.2.2.2),q7
      ⟨q9 z9,q9 z9⟩,?_⟩⟩
    ext x
    . simp only[wf,ws];exact⟨λh=>h.elim And.left (λhx=>G hx),λhx=>by
       rcases qc (H hx) with r|w
       . exact yh ⟨hx,r⟩
       . exact yi w⟩
    . simp only[wf,ws];exact⟨λh=>h.elim And.left (λhx=>I hx),λhx=>by
       rcases qc (L hx) with t|y
       . exact yh ⟨hx,t⟩
       . exact yi y⟩
   calc vk A C M<=∑q∈ℱ,#((q.2.2.1.powerset×ˢq.2.2.2.powerset).image λp=>(p.1∪q.1,p.2∪q.2.1)):=(qk f).trans qq
    _<=∑q∈ℱ,2^(#(q.2.2.1)+#(q.2.2.2)):=qm λq _=>by
     calc _<=#(q.2.2.1.powerset×ˢq.2.2.2.powerset):=j7
      _=2^(#(q.2.2.1)+#(q.2.2.2)):=by rw[qn,qo,qo,yf]
  have i:vk A C M<=(K+1)^2*(m+1)^K*2^(#(qstar.2.2.1)+#(qstar.2.2.2)):=by
   calc vk A C M<=∑q∈ℱ,2^(#(q.2.2.1)+#(q.2.2.2)):=e
    _<=∑_q∈ℱ,2^(#(qstar.2.2.1)+#(qstar.2.2.2)):=qm λq j=>y8 (o q j)
    _=#ℱ*2^(#(qstar.2.2.1)+#(qstar.2.2.2)):=by rw[qp,y7]
    _<=(K+1)^2*(m+1)^K*2^(#(qstar.2.2.1)+#(qstar.2.2.2)):=yd hℱcard
  have g:#(M∩(qstar.2.2.1×ˢqstar.2.2.2))<=#(qstar.2.2.1)*D:=by
   have f:M∩(qstar.2.2.1×ˢqstar.2.2.2)⊆qstar.2.2.1.biUnion (λa=>(qstar.2.2.2.filter λc=>(a,c)∈M).image (λc=>(a,c))):=by intro⟨a,c⟩ z;obtain⟨N,b⟩:=ws.mp z;obtain⟨u,P⟩:=q6 b;exact qh ⟨a,u,qj ⟨c,Q ⟨P,N⟩,rfl⟩⟩
   calc #(M∩(qstar.2.2.1×ˢqstar.2.2.2))<=∑a∈qstar.2.2.1,#((qstar.2.2.2.filter λc=>(a,c)∈M).image (λc=>(a,c))):=(qk f).trans qq
    _<=∑_a∈qstar.2.2.1,D:=qm λa u =>
     j7.trans (d.2.2.2.2.2.1 a u).le
    _=#(qstar.2.2.1)*D:=by rw[qp,y7]
  exact⟨qstar.2.2.1,qstar.2.2.2,d.2.2.1,d.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2,g,i⟩
·
  exfalso;have F:((∅ : l n),(∅ : l n))∈vj A C M:=by simp[vj]
  obtain⟨q,j,_⟩:=hℱcov _ F;exact hℱne ⟨q,j⟩}
lemma o1 : ∀ᶠ n:ℕ in atTop,
 let d:=zh n
 let e:=d*zh d
 10^6<=n/\10^24<=d/\10^12<=zh d/\
 (d:ℝ)<=(n:ℝ)^((1:ℝ)/ 2)/\(n:ℝ)^((1:ℝ)/ 2)/ 2<=(d:ℝ)/\
 (e:ℝ)<=(n:ℝ)^((3:ℝ)/ 4)/\(n:ℝ)^((3:ℝ)/ 4)/ 8<=(e:ℝ)/\
 Real.log (n:ℝ)<=(n:ℝ)^((1:ℝ)/ 8)/ 10^6/\
 Real.log ((n:ℝ)+1)<=2*(n:ℝ)^((1:ℝ)/ 8)/ 10^6/\
 (10^6:ℝ)<=(n:ℝ)^((1:ℝ)/ 8):=by{
have b:Tendsto (λn:ℕ=>Real.log (n:ℝ)/ ((n:ℝ)^((1:ℝ)/ 8))) atTop (nhds 0):=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/8)).tendsto_div_nhds_zero.comp
 tendsto_natCast_atTop_atTop
have w:∀ᶠ n:ℕ in atTop,Real.log (n:ℝ)/ ((n:ℝ)^((1:ℝ)/ 8)) < 1/10^6:=(tendsto_order.mp b).2 _ (by positivity);have c:∀ᶠ n:ℕ in atTop,10^48<=n:=jc _;filter_upwards [w,c] with n hn hnbig
let d:=zh n;let e:=d*zh d;have a:10^6<=n:=ym (by norm_num) hnbig;have f:10^24<=d:=by rw[Nat.le_sqrt];exact ym (by norm_num) hnbig
have k:10^12<=zh d:=by rw[Nat.le_sqrt];exact ym (by norm_num) f
have g:(d:ℝ)<=(n:ℝ)^((1:ℝ)/ 2):=by rw[←zr];exact Real.le_sqrt_of_sq_le (by rw[sq];exact_mod_cast Nat.sqrt_le n)
have r:(zh d:ℝ)<=(n:ℝ)^((1:ℝ)/ 4):=by
 have o:(zh d:ℝ)^2<=(d:ℝ):=by rw[sq];exact_mod_cast Nat.sqrt_le d
 have t:(zh d:ℝ)<=Real.sqrt (d:ℝ):=Real.le_sqrt_of_sq_le o;have x:Real.sqrt (d:ℝ)<=Real.sqrt ((n:ℝ)^((1:ℝ)/ 2)):=Real.sqrt_le_sqrt g;rw[zr] at t;rw[zr,zr,←js (by positivity)] at x;norm_num at x;exact t.trans x
have y:(e:ℝ)<=(n:ℝ)^((3:ℝ)/ 4):=by
 dsimp only[e];push_cast
 calc (d:ℝ)*(zh d:ℝ)<=(n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 4):=kb g r (by positivity) (by positivity)
  _=(n:ℝ)^((3:ℝ)/ 4):=by rw[←jd (by positivity)];norm_num
have i:∀m:ℕ,2<=zh m->(m:ℝ)^((1:ℝ)/ 2)/ 2<=(zh m:ℝ):=by
 intro m K;have o:(m:ℝ) < ((zh m:ℝ)+1)^2:=by rw[sq];exact_mod_cast Nat.lt_succ_sqrt m
 have t:(m:ℝ)^((1:ℝ)/ 2)<=(zh m:ℝ)+1:=by
  rw[←zr];exact Real.sqrt_le_iff.mpr ⟨by positivity,o.le⟩
 have x:(2:ℝ)<=(zh m:ℝ):=by exact_mod_cast K
 linarith only[t,x]
have j:(n:ℝ)^((1:ℝ)/ 2)/ 2<=(d:ℝ):=i n (ym (by norm_num) f);have u:(d:ℝ)^((1:ℝ)/ 2)/ 2<=(zh d:ℝ):=i d (ym (by norm_num) k);have z:(n:ℝ)^((3:ℝ)/ 4)/ 8<=(e:ℝ):=by
 have o:(n:ℝ)^((1:ℝ)/ 4)/ 4<=(zh d:ℝ):=by
  have F:((n:ℝ)^((1:ℝ)/ 2)/ 2)^((1:ℝ)/ 2)<=(d:ℝ)^((1:ℝ)/ 2):=jt (by positivity) j (by norm_num);have G:((n:ℝ)^((1:ℝ)/ 2)/ 2)^((1:ℝ)/ 2)=(n:ℝ)^((1:ℝ)/ 4)/ (2:ℝ)^((1:ℝ)/ 2):=by rw[kg (by positivity) (by positivity),←js (by positivity)];norm_num
  have H:(2:ℝ)^((1:ℝ)/ 2)<=2:=by
   calc (2:ℝ)^((1:ℝ)/ 2)<=(2:ℝ)^(1:ℝ):=zs (by norm_num) (by norm_num)
    _=2:=Real.rpow_one 2
  have I:(n:ℝ)^((1:ℝ)/ 4)/ 2<=(n:ℝ)^((1:ℝ)/ 4)/ (2:ℝ)^((1:ℝ)/ 2):=kh (by positivity) (by positivity) H;linarith only[F,G,I,u]
 dsimp only[e];push_cast
 calc (n:ℝ)^((3:ℝ)/ 4)/ 8=((n:ℝ)^((1:ℝ)/ 2)/ 2)*((n:ℝ)^((1:ℝ)/ 4)/ 4):=by
       have : (n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 4)=(n:ℝ)^((3:ℝ)/ 4):=by rw[←jd (by positivity)];norm_num
       linarith only[this]
  _<=(d:ℝ)*(zh d:ℝ):=kb j o (by positivity) (by positivity)
have q:Real.log (n:ℝ)<=(n:ℝ)^((1:ℝ)/ 8)/ 10^6:=by have p:(0:ℝ) < (n:ℝ)^((1:ℝ)/ 8):=kf (by positivity) _;linarith only[((kk p).mp hn).le]
have v:Real.log ((n:ℝ)+1)<=2*(n:ℝ)^((1:ℝ)/ 8)/ 10^6:=by
 have o:(n:ℝ)+1<=(n:ℝ)^2:=by
  have E:(2:ℝ)<=(n:ℝ):=by exact_mod_cast (ym (by norm_num) a)
  nlinarith only[E]
 have t:Real.log ((n:ℝ)+1)<=2*Real.log (n:ℝ):=by
  calc Real.log ((n:ℝ)+1)<=Real.log ((n:ℝ)^2):=ju (by positivity) o
   _=2*Real.log (n:ℝ):=by rw[jr];ring
 linarith only[t,q]
have D:(10^6:ℝ)<=(n:ℝ)^((1:ℝ)/ 8):=by
 have o:((10^6:ℝ))^(8:ℝ)<=(n:ℝ):=by
  have : (10^48:ℝ)<=(n:ℝ):=by exact_mod_cast hnbig
  norm_num at this ⊢;exact this
 calc (10^6:ℝ)=((10^6:ℝ)^(8:ℝ))^((1:ℝ)/ 8):=by rw[←js (by positivity)];norm_num
  _<=(n:ℝ)^((1:ℝ)/ 8):=jt (by positivity) o (by norm_num)
exact⟨a,f,k,g,j,y,z,q,v,D⟩}
inductive _zS108|mk
lemma o2 {A B:ℕ} (g:0 < A) (d:Real.log (A:ℝ)<=(B:ℝ)/ 2): A<=2^B:=by{
have e:(1:ℝ)/ 2 < Real.log 2:=by linarith only[Real.log_two_gt_d9]
have f:Real.log (A:ℝ)<=Real.log ((2^B:ℕ):ℝ):=by
 push_cast;rw[jr];nlinarith only[d,e,show (0:ℝ)<=(B:ℝ) by positivity]
exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp f}
lemma o3 : ∀ᶠ n:ℕ in atTop,
 let e:=zh n
 let d:=e*zh e
 n^4<=2^(n/(24*d)):=by{
filter_upwards [o1] with n hb
obtain⟨a,w,t,_,_,x,_,j,_,k⟩:=hb;let e:=zh n;let d:=e*zh e;have m:0 < d:=k8 (by dsimp only[e];omega) (by dsimp only[e];omega);apply o2 (by positivity);have g:Real.log ((n^4:ℕ):ℝ)=4*Real.log (n:ℝ):=by push_cast;rw[jr];ring
rw[g];have i:(n:ℝ)^((1:ℝ)/ 4)/ 24-1<=((n/(24*d):ℕ):ℝ):=by
 have o:n < n/(24*d)*(24*d)+24*d:=zm (by positivity);have u:(n:ℝ)<=((n/(24*d):ℕ):ℝ)*(24*(d:ℝ))+24*(d:ℝ):=by exact_mod_cast o.le
 have q:(n:ℝ)^((3:ℝ)/ 4)*(n:ℝ)^((1:ℝ)/ 4)=(n:ℝ):=by rw[←jd (by positivity)];norm_num
 have f:(0:ℝ) < 24*(d:ℝ):=by positivity
 have r:(n:ℝ)^((1:ℝ)/ 4)*(24*(d:ℝ))<=24*(n:ℝ):=by
  calc (n:ℝ)^((1:ℝ)/ 4)*(24*(d:ℝ))<=(n:ℝ)^((1:ℝ)/ 4)*(24*(n:ℝ)^((3:ℝ)/ 4)):=by gcongr
   _=24*((n:ℝ)^((3:ℝ)/ 4)*(n:ℝ)^((1:ℝ)/ 4)):=by ring
   _=24*(n:ℝ):=by rw[q]
 have y:(n:ℝ)^((1:ℝ)/ 4)/ 24<=(n:ℝ)/ (24*(d:ℝ)):=by rw[ki (by norm_num) f];linarith only[r]
 have z:(n:ℝ)/ (24*(d:ℝ))- 1<=((n/(24*d):ℕ):ℝ):=by rw[kl,kj f];linarith only[u]
 linarith only[y,z]
have v:(n:ℝ)^((1:ℝ)/ 8)*(10^6:ℝ)<=(n:ℝ)^((1:ℝ)/ 4):=by
 have h1':(n:ℝ)^((1:ℝ)/ 8)*(n:ℝ)^((1:ℝ)/ 8)=(n:ℝ)^((1:ℝ)/ 4):=by rw[←jd (by positivity)];norm_num
 have r:=jf k (by positivity:(0:ℝ)<=(n:ℝ)^((1:ℝ)/ 8));linarith only[h1',r]
linarith only[j,i,v,k]}
lemma o4 : ∀ᶠ n:ℕ in atTop,
 let d:=zh n
 let e:=d*zh d
 10^6<=n/\100<=d/\10*d<=e/\e<=n/100/\
 ((n+1)^2*(n+1)^(n/d))^n*(2^n*(n*d+1)*(n^2)^(n*d))<=2^(n*e/1000)/\
 (2*e+1)*(n^2)^(2*e)*(n+1)^4<=2^(n/100)/\
 n^4<=2^(n/(24*e))/\
 (2*n^3)^n*(2^n*(n*d+1)*(n^2)^(n*d))<=2^(n*e/100):=by{
filter_upwards [o1,o3] with n hb hB3_out
obtain⟨x,p,a,D,E,v,F,_,q,m⟩:=hb;let d:=zh n;let e:=d*zh d;have f:e<=n/100:=by
 have hr:(100:ℝ)*(e:ℝ)<=(n:ℝ):=by
  have w:(n:ℝ)^((3:ℝ)/ 4)*(n:ℝ)^((1:ℝ)/ 4)=(n:ℝ):=by rw[←jd (by positivity)];norm_num
  have M:(100:ℝ)<=(n:ℝ)^((1:ℝ)/ 4):=by
   have V:(1:ℝ)<=(n:ℝ)^((1:ℝ)/ 8):=by linarith only[m]
   have hb':(n:ℝ)^((1:ℝ)/ 8)*(n:ℝ)^((1:ℝ)/ 8)=(n:ℝ)^((1:ℝ)/ 4):=by rw[←jd (by positivity)];norm_num
   nlinarith only[V,hb',m]
  nlinarith only[v,w,M,show (0:ℝ)<=(n:ℝ)^((3:ℝ)/ 4) by positivity]
 have N:e*100<=n:=by exact_mod_cast (by linarith only[hr]:(e:ℝ)*100<=(n:ℝ))
 exact (zv).mpr N
have K:((n+1)^2*(n+1)^(n/d))^n*(2^n*(n*d+1)*(n^2)^(n*d))<=2^(n*e/1000):=by
 apply o2 (by positivity);have y:(n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 8)=(n:ℝ)^((5:ℝ)/ 8):=by rw[←jd (by positivity)];norm_num
 have b:(n:ℝ)^((5:ℝ)/ 8)*10^6<=(n:ℝ)^((3:ℝ)/ 4):=by
  have w:(n:ℝ)^((5:ℝ)/ 8)*(n:ℝ)^((1:ℝ)/ 8)=(n:ℝ)^((3:ℝ)/ 4):=by rw[←jd (by positivity)];norm_num
  nlinarith only[w,jf m (by positivity:(0:ℝ)<=(n:ℝ)^((5:ℝ)/ 8))]
 have w:(((n+1)^2*(n+1)^(n/d))^n*(2^n*(n*d+1)*(n^2)^(n*d)):ℕ)<=(n+1)^(n*(2+n/d)+n+2+2*(n*d)):=by
  have h6:2^n<=(n+1)^n:=y1 (by omega) n;have h7:n*d+1<=(n+1)^2:=by have : d<=n:=Nat.sqrt_le_self n;nlinarith only[this]
  have h9:(n^2)^(n*d)<=(n+1)^(2*(n*d)):=by rw[←yg];exact y1 (y4 n) _
  calc (((n+1)^2*(n+1)^(n/d))^n*(2^n*(n*d+1)*(n^2)^(n*d)))=(n+1)^(n*(2+n/d))*(2^n*(n*d+1)*(n^2)^(n*d)):=by rw[←yf,←yg,z3 (2+n/d) n]
   _<=(n+1)^(n*(2+n/d))*((n+1)^n*(n+1)^2*(n+1)^(2*(n*d))):=by gcongr
   _=(n+1)^(n*(2+n/d)+n+2+2*(n*d)):=by rw[yf,yf,yf];ring
 have i:Real.log ((((n+1)^2*(n+1)^(n/d))^n *(2^n*(n*d+1)*(n^2)^(n*d)):ℕ):ℝ)<=((n*(2+n/d)+n+2+2*(n*d):ℕ):ℝ)*Real.log ((n:ℝ)+1):=by
  have g:((((n+1)^2*(n+1)^(n/d))^n *(2^n*(n*d+1)*(n^2)^(n*d)):ℕ):ℝ)<=((n:ℝ)+1)^(n*(2+n/d)+n+2+2*(n*d)):=by exact_mod_cast w
  calc _<=Real.log (((n:ℝ)+1)^(n*(2+n/d)+n+2+2*(n*d))):=ju (by positivity) g
   _=_:=by rw[jr]
 have z:((n/d:ℕ):ℝ)<=2*(n:ℝ)^((1:ℝ)/ 2):=by
  have P:((n/d:ℕ):ℝ)*(d:ℝ)<=(n:ℝ):=by exact_mod_cast y2 n d
  have W:(n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 2)=(n:ℝ):=by rw[←jd (by positivity)];norm_num
  have R:(0:ℝ) < (n:ℝ)^((1:ℝ)/ 2):=by positivity
  have o:(0:ℝ)<=((n/d:ℕ):ℝ):=by positivity
  nlinarith only[P,W,R,E,o]
 have r:((n*(2+n/d)+n+2+2*(n*d):ℕ):ℝ)<=8*(n:ℝ)*(n:ℝ)^((1:ℝ)/ 2):=by
  push_cast;have g:(1:ℝ)<=(n:ℝ)^((1:ℝ)/ 2):=ke (by exact_mod_cast (by omega:1<=n)) (by norm_num);have S:(10:ℝ)<=(n:ℝ):=by exact_mod_cast (ym (by norm_num) x)
  nlinarith only[D,z,g,S]
 have j:(n:ℝ)*(n:ℝ)^((3:ℝ)/ 4)/ 20000<=((n*e/1000:ℕ):ℝ)/ 2:=by
  have t:n*e < n*e/1000*1000+1000:=zx;have g:(n:ℝ)*(e:ℝ)<=((n*e/1000:ℕ):ℝ)*1000+1000:=by exact_mod_cast t.le
  have G:(10^10:ℝ)<=(n:ℝ)*(n:ℝ)^((3:ℝ)/ 4):=by
   have X:(10^6:ℝ)<=(n:ℝ):=by exact_mod_cast x
   have T:(10^6:ℝ)<=(n:ℝ)^((3:ℝ)/ 4):=by have u:(n:ℝ)^((1:ℝ)/ 8)<=(n:ℝ)^((3:ℝ)/ 4):=zs (by exact_mod_cast (by omega:1<=n)) (by norm_num);linarith only[m,u]
   nlinarith only[X,T]
  have H:(0:ℝ)<=(n:ℝ):=by positivity
  nlinarith only[g,F,G,H]
 have k:0<=Real.log ((n:ℝ)+1):=kd (by linarith only[show (1:ℝ)<=(n:ℝ) by exact_mod_cast (by omega:1<=n)])
 calc _<=((n*(2+n/d)+n+2+2*(n*d):ℕ):ℝ)*Real.log ((n:ℝ)+1):=i
  _<=(8*(n:ℝ)*(n:ℝ)^((1:ℝ)/ 2))*(2*(n:ℝ)^((1:ℝ)/ 8)/ 10^6):=kb r q k (by positivity)
  _=16*(n:ℝ)*((n:ℝ)^((1:ℝ)/ 2)*(n:ℝ)^((1:ℝ)/ 8))/ 10^6:=by ring
  _=16*(n:ℝ)*(n:ℝ)^((5:ℝ)/ 8)/ 10^6:=by rw[y]
  _<=16*(n:ℝ)*((n:ℝ)^((3:ℝ)/ 4)/ 10^6)/ 10^6:=by
   have u:(n:ℝ)^((5:ℝ)/ 8)<=(n:ℝ)^((3:ℝ)/ 4)/ 10^6:=by linarith only[b]
   have o:(0:ℝ)<=(n:ℝ):=by positivity
   nlinarith only[u,o]
  _<=(n:ℝ)*(n:ℝ)^((3:ℝ)/ 4)/ 20000:=by
   have o:(0:ℝ)<=(n:ℝ)*(n:ℝ)^((3:ℝ)/ 4):=by positivity
   linarith only[o]
  _<=((n*e/1000:ℕ):ℝ)/ 2:=j
refine⟨x,ym (by norm_num) p,?_,f,K,?_,hB3_out,?_⟩
. calc 10*d=d*10:=by ring
   _<=d*zh d:=wy d (ym (by norm_num) a)
. apply o2 (by positivity);have w:(2*e+1)*(n^2)^(2*e)*(n+1)^4<=(n+1)^(4*e+5):=by
   have V:2*e+1<=n+1:=by omega
   have hb':(n^2)^(2*e)<=(n+1)^(4*e):=by
    rw[←yg,show 2*(2*e)=4*e by ring]
    exact y1 (y4 n) _
   calc (2*e+1)*(n^2)^(2*e)*(n+1)^4<=(n+1)*(n+1)^(4*e)*(n+1)^4:=by gcongr
    _=(n+1)^(4*e+5):=by rw[yf];ring
  have i:Real.log (((2*e+1)*(n^2)^(2*e)*(n+1)^4:ℕ):ℝ)<=((4*e+5:ℕ):ℝ)*Real.log ((n:ℝ)+1):=by
   have g:(((2*e+1)*(n^2)^(2*e)*(n+1)^4:ℕ):ℝ)<=((n:ℝ)+1)^(4*e+5):=by exact_mod_cast w
   calc _<=Real.log (((n:ℝ)+1)^(4*e+5)):=ju (by positivity) g
    _=_:=by rw[jr]
  have Y:(n:ℝ)^((3:ℝ)/ 4)*(n:ℝ)^((1:ℝ)/ 8)=(n:ℝ)^((7:ℝ)/ 8):=by rw[←jd (by positivity)];norm_num
  have c:(n:ℝ)^((7:ℝ)/ 8)*10^6<=(n:ℝ):=by
   have h1':(n:ℝ)^((7:ℝ)/ 8)*(n:ℝ)^((1:ℝ)/ 8)=(n:ℝ):=by rw[←jd (by positivity)];norm_num
   have M:=jf m (by positivity:(0:ℝ)<=(n:ℝ)^((7:ℝ)/ 8));linarith only[h1',M]
  have r:((4*e+5:ℕ):ℝ)<=5*(n:ℝ)^((3:ℝ)/ 4):=by
   push_cast;have h5:(5:ℝ)<=(n:ℝ)^((3:ℝ)/ 4):=by have u:(n:ℝ)^((1:ℝ)/ 8)<=(n:ℝ)^((3:ℝ)/ 4):=zs (by exact_mod_cast (by omega:1<=n)) (by norm_num);linarith only[m,u]
   linarith only[v,h5]
  have j:(n:ℝ)/ 400<=((n/100:ℕ):ℝ)/ 2:=by
   have t:n < n/100*100+100:=zx;have g:(n:ℝ)<=((n/100:ℕ):ℝ)*100+100:=by exact_mod_cast t.le
   have U:(10^6:ℝ)<=(n:ℝ):=by exact_mod_cast x
   linarith only[g,U]
  have k:0<=Real.log ((n:ℝ)+1):=kd (by linarith only[show (1:ℝ)<=(n:ℝ) by exact_mod_cast (by omega:1<=n)])
  calc _<=((4*e+5:ℕ):ℝ)*Real.log ((n:ℝ)+1):=i
   _<=(5*(n:ℝ)^((3:ℝ)/ 4))*(2*(n:ℝ)^((1:ℝ)/ 8)/ 10^6):=kb r q k (by positivity)
   _=10*((n:ℝ)^((3:ℝ)/ 4)*(n:ℝ)^((1:ℝ)/ 8))/ 10^6:=by ring
   _=10*(n:ℝ)^((7:ℝ)/ 8)/ 10^6:=by rw[Y]
   _<=(n:ℝ)/ 400:=by
    have o:(0:ℝ)<=(n:ℝ):=by positivity
    linarith only[c,o]
   _<=((n/100:ℕ):ℝ)/ 2:=j
. have Z:2<=n/d:=by
   rw[zk (by dsimp only[d];omega)];have L:d<=e:=zn d (by dsimp only[d];omega);have hD0_le':e<=n/100:=f;omega
  have I:2*n^3<=(n+1)^2*(n+1)^(n/d):=by
   have h0:2<=n:=by omega
   calc 2*n^3<=(n+1)^4:=by nlinarith only[h0,kn n]
    _=(n+1)^2*(n+1)^2:=by ring
    _<=(n+1)^2*(n+1)^(n/d):=ye (y0 (by omega) Z)
  calc (2*n^3)^n*(2^n*(n*d+1)*(n^2)^(n*d))<=((n+1)^2*(n+1)^(n/d))^n*(2^n*(n*d+1)*(n^2)^(n*d)):=yd (y1 I n)
   _<=2^(n*e/1000):=K
   _<=2^(n*e/100):=y8 (jz (by norm_num) (by norm_num))}
lemma o5 {α : Type*} [DecidableEq α] (s₁ s₂:Finset α) (f : α->ℕ): ∑x∈s₁∪s₂,f x<=∑x∈s₁,f x+∑x∈s₂,f x:=(Nat.le_add_right _ _).trans (sum_union_inter (s₁:=s₁) (s₂:=s₂) (f:=f)).le
lemma o6 {α d:Type*} [DecidableEq d] (s:Finset α) (t : α->Finset d) (f:d->ℕ): ∑x∈s.biUnion t,f x<=∑a∈s,∑x∈t a,f x:=by
 classical
 induction s using Finset.induction_on with
 |empty=>simp
 |@insert a s ha ih =>
  rw[biUnion_insert,sum_insert ha];exact (o5 (t a) (s.biUnion t) f).trans
   (za ih _)
lemma o7 (a b a0 b0:ℕ) (d:a0<=a) (e:b0<=b): a*b-a0*b0+(a-a0)*(b-b0)=(a-a0)*b+(b-b0)*a:=by
 have f:a0*b0<=a*b:=wz d e;zify [f,d,e];ring
lemma o8 {n:ℕ} (o:0 < n) (E:q0 n) (L:ℕ): #((O E).filter λM=>#M<=L)<=(L+1)*(n^2)^L:=by{
have d:#E<=n^2:=(zu E);rw[j0,←qz (g:=Finset.card)
 (t:=yp (L+1))
 (λS f=>w7.mpr (z1 (J f).2))]
calc ∑k∈yp (L+1),∑_S∈((O E).filter λS=>#S<=L).filter (λS=>#S=k),1<=∑_k∈yp (L+1),(n^2)^L:=by
      apply qm;intro k m;have j:k<=L:=z2.mp (w7.mp m);rw[qp,y7,mul_one];have i:((O E).filter λS=>#S<=L).filter (λS=>#S=k)⊆E.powersetCard k:=by intro S f;rw[w8];exact⟨q8 (J (J f).1).1,(J f).2⟩
      have e:(#E).choose k*k.factorial=(#E).descFactorial k:=(Nat.mul_comm _ _).trans (zq _ _).symm
      calc #(((O E).filter λS=>#S<=L).filter (λS=>#S=k))<=#(E.powersetCard k):=qk i
       _=(#E).choose k:=wp k E
       _<=(#E).choose k*k.factorial:=zn _ (jq k)
       _=(#E).descFactorial k:=e
       _<=#E^k:=jb _ _
       _<=(n^2)^k:=y1 d k
       _<=(n^2)^L:=y0 (by positivity) j
 _=(L+1)*(n^2)^L:=by rw[qp,wr,y7]}
lemma o9 {n:ℕ} (A C:l n) (b f g:ℕ) (h9:10^6<=n) (E:1000<=g) (hf:#A<=435*n/1000) (hg:#C<=435*n/1000) (hh:48*n/100<=b) (K:b<=n) (hb:((n+1)^2*(n+1)^(n/f))^n*(2^n*(n*f+1)*(n^2)^(n*f))<=2^(n*g/1000)):
 let G:=(O (A×ˢC)).erase ∅
 let j:=G.filter λM =>
  ∃d e:l n,d⊆A/\e⊆C/\#(M∩(d×ˢe))<=n*f/\g/2<=(#A-#d)+(#C-#e)/\vk A C M<=(n+1)^2*(n+1)^(n/f)*2^(#d+#e)
 ∑M∈j,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=by{
classical
intro G j;have r:4*n/100+#A<=b/\4*n/100+#C<=b:=by omega
by_cases V:g/2<=#A+#C
. let i:=(O A×ˢO C).filter λp =>
   g/2<=(#A-#(p.1))+(#C-#(p.2))
  let k (p:l n × l n):=
   j.filter λM=>#(M∩(p.1×ˢp.2))<=n*f/\vk A C M<=(n+1)^2*(n+1)^(n/f)*2^(#(p.1)+#(p.2))
  have L:j⊆i.biUnion k:=by intro M x;obtain⟨hn,d,e,a,c,hE,D,h4⟩:=J x;exact qh ⟨(d,e),Q ⟨q7 ⟨q9 a,q9 c⟩,D⟩,Q ⟨x,hE,h4⟩⟩
  have N:∑M∈j,(vk A C M)^b <=∑p∈i,∑M∈k p,(vk A C M)^b:=by
   calc ∑M∈j,(vk A C M)^b<=∑M∈i.biUnion k,(vk A C M)^b:=j4 L (λ_ _ _=>zo _)
    _<=∑p∈i,∑M∈k p,(vk A C M)^b:=o6 _ _ _
  have P:∀p∈i,∑M∈k p,(vk A C M)^b <=((n+1)^2*(n+1)^(n/f))^n*((n*f+1)*(n^2)^(n*f))*2^(b*(#A+#C)- (4*n/100)*(g/2)):=by
   intro⟨d,e⟩ hp;obtain⟨H,D⟩:=J hp;have a:d⊆A:=q8 (q6 H).1;have c:e⊆C:=q8 (q6 H).2;have W:#d<=#A:=qk a;have X:#e<=#C:=qk c;have t:#(k (d,e))<=(n*f+1)*(n^2)^(n*f)*2^(#A*#C-#d*#e):=by
    let q:=(O (d×ˢe)).filter λS=>#S<=n*f;let m:=(O ((A×ˢC)\(d×ˢe)));let R:q0 n->q0 n × q0 n:=
     λM=>(M∩(d×ˢe),M\(d×ˢe))
    have T:∀M∈k (d,e),R M∈q×ˢm:=by
     intro M x;obtain⟨h5,hE,_⟩:=J x;have Y:M⊆A×ˢC:=q8 (w4.mp (J h5).1).2;exact q7
      ⟨Q ⟨q9 z9,hE⟩,q9 (ji Y (j8 _))⟩
    have Z:Set.InjOn R ↑(k (d,e)):=by intro h6 _ h7 _ I;simp only[R,yx] at I;rw[←jw h6 (d×ˢe),←jw h7 (d×ˢe),I.1,I.2]
    have U:d×ˢe⊆A×ˢC:=product_subset_product a c;have w:#m=2^(#A*#C-#d*#e):=by rw[qo,qu U,qn,qn]
    calc #(k (d,e))<=#(q×ˢm):=qy R T Z
     _=#q*#m:=qn _ _
     _<=((n*f+1)*(n^2)^(n*f))*2^(#A*#C-#d*#e):=by rw[w];exact yd (o8 (by omega) (d×ˢe) (n*f))
   have y:(#A*#C-#d*#e)+b*(#d+#e)<=b*(#A+#C)- (4*n/100)*(g/2):=by
    let u:=#A-#d;let v:=#C-#e;have z:#A*#C-#d*#e+u*v=u*#C+v*#A:=o7 #A #C #d #e W X;have hi:(4*n/100)*(g/2)+(#A*#C-#d*#e)<=b*(u+v):=by
     have h1:(4*n/100)*(g/2)<=(4*n/100)*(u+v):=ye D;have h2:(4*n/100)*u+u*#C<=b*u:=by
      calc (4*n/100)*u+u*#C=(4*n/100+#C)*u:=by ring
       _<=b*u:=wx u r.2
     have h3:(4*n/100)*v+v*#A<=b*v:=by
      calc (4*n/100)*v+v*#A=(4*n/100+#A)*v:=by ring
       _<=b*v:=wx v r.1
     nlinarith only[h1,h2,h3,z]
    have h8:b*(#d+#e)+b*(u+v)=b*(#A+#C):=by rw[←mul_add];congr 1;omega
    omega
   calc ∑M∈k (d,e),(vk A C M)^b<=∑_M∈k (d,e),(((n+1)^2*(n+1)^(n/f))*2^(#d+#e))^b:=by apply qm;intro M x;exact y1 (J x).2.2 b
    _=#(k (d,e))*(((n+1)^2*(n+1)^(n/f))^b*2^(b*(#d+#e))):=by rw[qp,y7,mul_pow,←yg,z3 (#d+#e) b]
    _<=((n*f+1)*(n^2)^(n*f)*2^(#A*#C-#d*#e))*(((n+1)^2*(n+1)^(n/f))^n*2^(b*(#d+#e))):=by apply wz t;exact yd (y0 (by positivity) K)
    _=((n+1)^2*(n+1)^(n/f))^n*((n*f+1)*(n^2)^(n*f))*2^((#A*#C-#d*#e)+b*(#d+#e)):=by rw[yf];ring
    _<=((n+1)^2*(n+1)^(n/f))^n*((n*f+1)*(n^2)^(n*f))*2^(b*(#A+#C)- (4*n/100)*(g/2)):=ye (y8 y)
  have o:#i<=2^n:=by
   calc #i<=#(O A×ˢO C):=qk (y9)
    _=2^(#A+#C):=by rw[qn,qo,qo,yf]
    _<=2^n:=y8 (by omega)
  calc ∑M∈j,(vk A C M)^b<=∑_p∈i,((n+1)^2*(n+1)^(n/f))^n*((n*f+1)*(n^2)^(n*f))*2^(b*(#A+#C)- (4*n/100)*(g/2)):=N.trans (qm P)
   _=#i*(((n+1)^2*(n+1)^(n/f))^n*((n*f+1)*(n^2)^(n*f))*2^(b*(#A+#C)- (4*n/100)*(g/2))):=by rw[qp,y7]
   _<=2^n*(((n+1)^2*(n+1)^(n/f))^n*((n*f+1)*(n^2)^(n*f))*2^(b*(#A+#C)- (4*n/100)*(g/2))):=yd o
   _=(((n+1)^2*(n+1)^(n/f))^n*(2^n*(n*f+1)*(n^2)^(n*f)))*2^(b*(#A+#C)- (4*n/100)*(g/2)):=by ring
   _<=2^(n*g/1000)*2^(b*(#A+#C)- (4*n/100)*(g/2)):=yd hb
   _=2^(n*g/1000+(b*(#A+#C)- (4*n/100)*(g/2))):=by rw[←yf]
   _<=2^(b*(#A+#C)- n/100-4):=by
    apply y8;have h1:n*g/1000+n/100+4<=(4*n/100)*(g/2):=by
     have ha:n*g/1000*1000<=n*g:=y2 _ _;have hb':n/100*100<=n:=y2 _ _;have hd:g<=2*(g/2)+1:=by omega
     have he:3*n<=(4*n/100)*100:=by omega
     nlinarith only[ha,hb',hd,he,E,h9]
    have hq:(4*n/100)*(g/2)<=b*(#A+#C):=wz (by omega) V;omega
. have F:j=∅:=by
   rw[zf];intro M x;obtain⟨_,d,e,_,_,_,D,_⟩:=J x;omega
  rw[F,jx];exact zo _}
open Classical in
lemma oa {n:ℕ} (A C:l n) (M:q0 n) (d:ℕ):
 let j:=A.filter λa=>d<=vt M C a
 let k:=C.filter λc=>d<=vu M A c
 let remE:=M∩((A\j)×ˢ(C\k))
 ∃e:ℕ,#remE<=2*d*e/\(remE.Nonempty->1<=e)/\vk A C M*4^e <=3^e*2^(#A+#C-(#j+#k))+4^e*((#j+#k)*2^(#A+#C-d)):=by{
classical
intro j k remE;let U:=j;let W:=k;let A':=A\U;let C':=C\W;let M':=remE;have H:U⊆A:=y9;have I:W⊆C:=y9;have ho:#A'=#A-#U:=qu H;have hr:#C'=#C-#W:=qu I;have R:M'⊆A'×ˢC':=z9;have hdegA':∀a∈A',#(C'.filter λc=>(a,c)∈M')<=d:=by
 intro a t;obtain⟨hk,Z⟩:=qa t;have V:vt M C a < d:=by by_contra y;push Not at y;exact Z (Q ⟨hk,y⟩)
 have f:C'.filter (λc=>(a,c)∈M')⊆C.filter (λc=>(a,c)∈M):=by intro c u;obtain⟨hl,b⟩:=J u;exact Q ⟨(qa hl).1,(ws.mp b).1⟩
 exact (qk f).trans V.le
have hdegC':∀c∈C',#(A'.filter λa=>(a,c)∈M')<=d:=by
 intro c u;obtain⟨hm,h0⟩:=qa u;have V:vu M A c < d:=by by_contra y;push Not at y;exact h0 (Q ⟨hm,y⟩)
 have f:A'.filter (λa=>(a,c)∈M')⊆A.filter (λa=>(a,c)∈M):=by intro a t;obtain⟨hn,b⟩:=J t;exact Q ⟨(qa hn).1,(ws.mp b).1⟩
 exact (qk f).trans V.le
obtain⟨F,D,h3,hi⟩:=vp R hdegA' hdegC';let e:=#F;have h2ν_le : 2*e<=#A'+#C':=by
 have h1:e<=#A':=by
  have v:∀p∈F,p.1∈A':=λp G=>(D.2.1 p G).1;refine qy Prod.fst v ?_
  intro p G q hq h4;by_contra X;exact (D.2.2 p G q hq X).1 h4
 have h2:e<=#C':=by
  have v:∀p∈F,p.2∈C':=λp G=>(D.2.1 p G).2;refine qy Prod.snd v ?_
  intro p G q hq h4;by_contra X;exact (D.2.2 p G q hq X).2 h4
 omega
let g:=(vj A C M).filter λst=>Disjoint st.1 U/\Disjoint st.2 W;let i:=(vj A C M)\g;have w:g⊆vj A' C' M':=by
 intro⟨S,T⟩ h5;obtain⟨hI,h6,h7⟩:=J h5;obtain⟨h8,x⟩:=J hI;obtain⟨K,L⟩:=q6 h8;refine Q ⟨q7 ⟨q9 ?_,q9 ?_⟩,?_⟩
 . intro a t;exact qb ⟨q8 K t,qv.mp h6 t⟩
 . intro c u;exact qb ⟨q8 L u,qv.mp h7 u⟩
 . intro a t c u b;exact x a t c u (ws.mp b).1
have o:#g*4^e<=3^e*2^(#A+#C-(#U+#W)):=by
 have h1:#g<=3^e*2^(#A'+#C' - 2*e):=(qk w).trans (vo D);have hg:4^e=2^(2*e):=by rw[yg];norm_num
 have Y:#A'+#C'=#A+#C-(#U+#W):=by have hw:#U<=#A:=qk H;have hx:#W<=#C:=qk I;omega
 calc #g*4^e<=(3^e*2^(#A'+#C' - 2*e))*2^(2*e):=by rw[hg];exact yd h1
  _=3^e*(2^(#A'+#C' - 2*e)*2^(2*e)):=by ring
  _=3^e*2^(#A'+#C'):=by rw[←yf,ja h2ν_le]
  _=3^e*2^(#A+#C-(#U+#W)):=by rw[Y]
have r:#i<=(#U+#W)*2^(#A+#C-d):=by
 have hh:i ⊆U.biUnion (λa=>(O A)×ˢ(O (C\(C.filter λc=>(a,c)∈M))))∪W.biUnion (λc=>(O (A\(A.filter λa=>(a,c)∈M)))×ˢO C):=by
  intro⟨S,T⟩ h5;obtain⟨hI,E⟩:=qa h5;obtain⟨h8,x⟩:=J hI;obtain⟨K,L⟩:=q6 h8;have m:¬(Disjoint S U/\Disjoint T W):=λh =>
   E (Q ⟨hI,h⟩)
  rw[not_and_or] at m;rcases m with h9|hb
  . rw[not_disjoint_iff] at h9;obtain⟨a,N,Z⟩:=h9;apply qe;refine qh ⟨a,Z,q7 ⟨K,q9 ?_⟩⟩;intro c P;exact qb ⟨q8 L P,λhmem =>
     x a N c P (J hmem).2⟩
  . rw[not_disjoint_iff] at hb;obtain⟨c,P,h0⟩:=hb;apply qf;refine qh ⟨c,h0,q7 ⟨q9 ?_,L⟩⟩;intro a N;exact qb ⟨q8 K N,λhmem =>
     x a N c P (J hmem).2⟩
 have h1:#(U.biUnion (λa=>(O A)×ˢ(O (C\(C.filter λc=>(a,c)∈M)))))<=#U*2^(#A+#C-d):=by
  calc _<=∑a∈U,#(O A×ˢ(O (C\(C.filter λc=>(a,c)∈M)))):=qq
   _<=∑_a∈U,2^(#A+#C-d):=by apply qm;intro a t;have hy:d<=#(C.filter λc=>(a,c)∈M):=(J t).2;have f:C.filter (λc=>(a,c)∈M)⊆C:=y9;have hs:#(C.filter λc=>(a,c)∈M)<=#C:=qk f;rw[qn,qo,qo,qu f,←yf];exact y8 (by omega)
   _=#U*2^(#A+#C-d):=by rw[qp,y7]
 have h2:#(W.biUnion (λc=>(O (A\(A.filter λa=>(a,c)∈M)))×ˢO C))<=#W*2^(#A+#C-d):=by
  calc _<=∑c∈W,#((O (A\(A.filter λa=>(a,c)∈M)))×ˢO C):=qq
   _<=∑_c∈W,2^(#A+#C-d):=by apply qm;intro c u;have hz:d<=#(A.filter λa=>(a,c)∈M):=(J u).2;have f:A.filter (λa=>(a,c)∈M)⊆A:=y9;have ht:#(A.filter λa=>(a,c)∈M)<=#A:=qk f;rw[qn,qo,qo,qu f,←yf];exact y8 (by omega)
   _=#W*2^(#A+#C-d):=by rw[qp,y7]
 have hu:=(qk hh).trans (qr _ _);linarith only[hu,h1,h2]
have z:vk A C M=#g+#i:=by
 dsimp only[vk,i];have f:g⊆vj A C M:=y9
 have:=j5 f
 omega
refine⟨e,h3,hi,?_⟩;rw[z,add_mul];exact z0 o (by
 rw[z3 (#i) (4^e)];exact wy (4^e) r)}
lemma ob : ∀ᶠ n:ℕ in atTop,∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100):=by{
classical
filter_upwards [o4] with n ⟨hn6,hD1_100,h74,hD0_ub,hB1,hB2,hB3,hB4⟩
intro A C b a5 a6 h13 a7;by_cases aa:#A=0\/#C=0
. have h28:A×ˢC=∅:=by
   rcases aa with hl|hu
   . rw[jy.mp hl];simp
   . rw[jy.mp hu];simp
  have h15:(O (A×ˢC)).erase ∅=∅:=by simp[h28]
  rw[h15,jx];exact zo _
have h89:1<=#A:=by omega
have h90:1<=#C:=by omega
let m:=zh n;let d:=m*zh m;have h16:0 < m:=by dsimp only[m];omega
have hD10':10*m<=d:=h74;have ab:1000<=d:=by dsimp only[d,m];omega
have lw:0 < d:=by omega
have l7:#A<=n:=(zt A);have lx:#C<=n:=(zt C);have hh:∀(E:q0 n) (L:ℕ),#((O E).filter λM=>#M<=L)<=(L+1)*(n^2)^L:=o8 (by omega);let l8:=(O (A×ˢC)).erase ∅;have h53:∀M∈l8,∃j o:l n,j⊆A/\o⊆C/\(∀a∈j,vt M o a < m)/\(∀c∈o,vu M j c < m)/\#(M∩(j×ˢo))<=#j*m/\vk A C M<=((#A+#C)/ m+1)^2*(#A+#C+1)^((#A+#C)/ m)*2^(#j+#o):=λM _=>o0 A C M m h16;let hm:=l8.filter λM =>
  ∃j o:l n,j⊆A/\o⊆C/\#(M∩(j×ˢo))<=n*m/\d/2<=(#A-#j)+(#C-#o)/\vk A C M<=(n+1)^2*(n+1)^(n/m)*2^(#j+#o)
let hb:=l8\hm;have h29:∑M∈hm,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=o9 A C b m d hn6 ab a5 a6 h13 a7 hB1;let x (M:q0 n):=A.filter λa=>d<=vt M C a;let y (M:q0 n):=C.filter λc=>d<=vu M A c;let G (M:q0 n):=M∩((A\x M)×ˢ(C\y M));have hn:∀M∈hb,∃j o:l n,j⊆A/\o⊆C/\#(M∩(j×ˢo))<=n*m/\(#A-#j)+(#C-#o) < d/2/\#(x M)+#(y M) < d/2:=by
  intro M I;obtain⟨h45,h65⟩:=qa I;obtain⟨j,o,hl,hu,h66,h67,hE,h75⟩:=h53 M h45;have h30:#(M∩(j×ˢo))<=n*m:=hE.trans (wx m ((qk hl).trans l7));have hind':vk A C M<=(n+1)^2*(n+1)^(n/m)*2^(#j+#o):=by
   have h76:#A+#C<=n:=by omega
   have hi:(#A+#C)/ m<=n/m:=zb h76;have h1:(#A+#C)/ m+1<=n+1:=by
    have:=zc (#A+#C) m;omega
   have h2:(#A+#C+1)^((#A+#C)/ m)<=(n+1)^(n/m):=(y1 (by omega) _).trans (y0 (by omega) hi);exact h75.trans (yd (wz (y1 h1 2) h2))
  have h31:(#A-#j)+(#C-#o) < d/2:=by by_contra lf;push Not at lf;exact h65 (Q ⟨h45,j,o,hl,hu,h30,lf,hind'⟩)
  have l1:x M⊆A\j:=by
   intro a ha;obtain⟨haA,hda⟩:=J ha;refine qb ⟨haA,λha0=>?_⟩;have hlt:=h66 a ha0;have lg:C.filter (λc=>(a,c)∈M)⊆(o.filter λc=>(a,c)∈M)∪(C\o):=by
    intro c hc;obtain⟨hcC,hM'⟩:=J hc;by_cases hc0:c∈o
    . exact yb (Q ⟨hc0,hM'⟩)
    . exact yc (qb ⟨hcC,hc0⟩)
   have h17:vt M C a<=vt M o a+(#C-#o):=by rw[←qu hu];exact (qk lg).trans (qr _ _)
   omega
  have l2:y M⊆C\o:=by
   intro c hc;obtain⟨hcC,hdc⟩:=J hc;refine qb ⟨hcC,λhc0=>?_⟩;have hlt:=h67 c hc0;have lg:A.filter (λa=>(a,c)∈M)⊆(j.filter λa=>(a,c)∈M)∪(A\j):=by
    intro a ha;obtain⟨haA,hM'⟩:=J ha;by_cases ha0:a∈j
    . exact yb (Q ⟨ha0,hM'⟩)
    . exact yc (qb ⟨haA,ha0⟩)
   have h17:vu M A c<=vu M j c+(#A-#j):=by rw[←qu hl];exact (qk lg).trans (qr _ _)
   omega
  have hd:#(x M)+#(y M) < d/2:=by have h1:#(x M)<=#A-#j:=(qk l1).trans (by rw[qu hl]);have h2:#(y M)<=#C-#o:=(qk l2).trans (by rw[qu hu]);omega
  exact⟨j,o,hl,hu,h30,h31,hd⟩
have T:∀M∈hb,∃q:ℕ,#(G M)<=2*d*q/\((G M).Nonempty->1<=q)/\vk A C M*4^q <=3^q*2^(#A+#C-(#(x M)+#(y M)))+4^q*((#(x M)+#(y M))*2^(#A+#C-d)):=λM _=>oa A C M d;have l3:∀e q:ℕ,2*d < e->e<=2*d*q->e*(n/(24*d))+n/100+5<=q*b/3:=by
  intro e q he li;have h1:e*(n/(24*d))*(24*d)<=e*n:=by
   calc e*(n/(24*d))*(24*d)=e*((n/(24*d))*(24*d)):=by ring
    _<=e*n:=wy e (y2 n (24*d))
  have h2:(n/100+6)*(24*d)<=(n/100+6)*(12*e):=ye (by omega);have h3:(q*b/3+1)*(24*d)>=4*e*b:=by
   have ha:q*b < (q*b/3+1)*3:=by omega
   have hb1:4*e*b<=4*(2*d*q)*b:=wx b (wy 4 li);nlinarith only[ha,hb1,lw]
  have h4:4*e*b>=4*e*(48*n/100):=ye h13;have h5:(n/100)*100<=n:=y2 n 100;have h6:47*n<=(48*n/100)*100:=by omega
  have h7:(e*(n/(24*d))+n/100+5)*(24*d) < (q*b/3+1)*(24*d):=by nlinarith only[h1,h2,h3,h4,h5,h6,he,lw,hn6]
  have h8:e*(n/(24*d))+n/100+5 < q*b/3+1:=lt_of_mul_lt_mul_right h7 (zo _);omega
have lc:(n^2+1)^b<=3*(n^2)^b:=by
  have h18:(0:ℝ) < (n:ℝ)^2:=by positivity
  have h1:(((n^2+1:ℕ):ℝ)/ ((n^2:ℕ):ℝ))^b<=3:=by
   have h77:((n^2+1:ℕ):ℝ)/ ((n^2:ℕ):ℝ)=1/((n:ℝ)^2)+1:=by push_cast;field_simp;ring
   rw[h77]
   calc (1/((n:ℝ)^2)+1)^b<=(Real.exp (1/((n:ℝ)^2)))^b:=by apply pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _)
    _=Real.exp ((b:ℝ)*(1/((n:ℝ)^2))):=by rw[←Real.exp_nat_mul]
    _<=Real.exp 1:=by
     apply Real.exp_le_exp.mpr;have hbn:(b:ℝ)<=(n:ℝ):=by exact_mod_cast a7
     have hn1:(1:ℝ)<=(n:ℝ):=by exact_mod_cast (by omega:1<=n)
     rw[mul_one_div,div_le_one h18];nlinarith only[hbn,hn1]
    _<=3:=by linarith only[Real.exp_one_lt_d9]
  have h2:(((n^2+1)^b:ℕ):ℝ)<=((3*(n^2)^b:ℕ):ℝ):=by have hi:=h1;rw[div_pow,kj (by positivity)] at hi;push_cast at hi ⊢;linarith only[hi]
  exact_mod_cast h2
have ly:n<=2^(n/200):=by
  have h1:(n+1)^4<=2^(n/100):=ym (Nat.le_mul_of_pos_left _ (by positivity)) hB2;have h2:n^4<=2^(4*(n/200)):=by
   calc n^4<=(n+1)^4:=y1 (y4 n) 4
    _<=2^(n/100):=h1
    _<=2^(4*(n/200)):=y8 (by omega)
  rw[z3 4,yg] at h2;by_contra hgt;push Not at hgt;have h3:(2^(n/200))^4 < n^4:=Nat.pow_lt_pow_left hgt (by norm_num);omega
have l4:∀(E:q0 n) (e:ℕ),#(E.powersetCard e)<=n^(2*e):=by
  intro E e;have h55:#E<=n^2:=(zu E);have lz:(#E).choose e*e.factorial=(#E).descFactorial e:=(Nat.mul_comm _ _).trans (zq _ _).symm
  calc #(E.powersetCard e)=(#E).choose e:=wp e E
   _<=(#E).choose e*e.factorial:=zn _ (jq e)
   _=(#E).descFactorial e:=lz
   _<=#E^e:=jb _ _
   _<=(n^2)^e:=y1 h55 e
   _=n^(2*e):=by rw[←yg]
let M2a:=hb.filter λM=>#(x M)+#(y M)=0;let w:=M2a.filter λM=>#M<=2*d;let i:=M2a.filter λM=>2*d < #M;let a0:=hb.filter λM=>0 < #(x M)+#(y M);let h78 (M:q0 n):Prop:=
  ∃q:ℕ,#(G M)<=2*d*q/\(vk A C M)^b*2^(q*b/3)<=3*2^(b*(#A+#C-(#(x M)+#(y M))))
let M2b:=a0.filter h78;let H:=M2b.filter λM=>#(G M)<=2*d;let F:=M2b.filter λM=>2*d < #(G M);let X:=a0\M2b;have ac:∀M∈X,vk A C M<=2*n^3*2^(#A+#C-d):=by
  intro M I;obtain⟨ld,h50⟩:=qa I;obtain⟨P,l6⟩:=J ld;obtain⟨q,h0,_,hw⟩:=T M P;let r:=#(x M);let s:=#(y M);let T1:=3^q*2^(#A+#C-(r+s));let T2:=4^q*((r+s)*2^(#A+#C-d));have hlt:T1 < n^2*T2:=by
   by_contra lf;push Not at lf;have h1:n^2*(vk A C M*4^q)<=(n^2+1)*T1:=by
    calc n^2*(vk A C M*4^q)<=n^2*(T1+T2):=ye hw
     _=n^2*T1+n^2*T2:=by ring
     _<=n^2*T1+T1:=za lf _
     _=(n^2+1)*T1:=by ring
   have h2:(n^2)^b*((vk A C M)^b*4^(q*b))<=(3*(n^2)^b)*(3^(q*b)*2^(b*(#A+#C-(r+s)))):=by have hp:=y1 h1 b;dsimp only[T1] at hp;rw[mul_pow,mul_pow,mul_pow,mul_pow,←yg 4,←yg 3,←yg 2,z3 (#A+#C-(r+s)) b] at hp;exact hp.trans (yd lc)
   have h3:(vk A C M)^b*4^(q*b)<=3*(3^(q*b)*2^(b*(#A+#C-(r+s)))):=by
    have hq:0 < (n^2)^b:=by positivity
    have h2':(n^2)^b*((vk A C M)^b*4^(q*b))<=(n^2)^b*(3*(3^(q*b)*2^(b*(#A+#C-(r+s))))):=by linarith only[h2]
    exact ka h2' hq
   have h4:(vk A C M)^b*2^(q*b/3)*4^(q*b)<=3*2^(b*(#A+#C-(r+s)))*4^(q*b):=by
    calc (vk A C M)^b*2^(q*b/3)*4^(q*b)=((vk A C M)^b*4^(q*b))*2^(q*b/3):=by ring
     _<=(3*(3^(q*b)*2^(b*(#A+#C-(r+s)))))*2^(q*b/3):=yd h3
     _=3*2^(b*(#A+#C-(r+s)))*(3^(q*b)*2^(q*b/3)):=by ring
     _<=3*2^(b*(#A+#C-(r+s)))*4^(q*b):=ye (rl (q*b))
   have h5:(vk A C M)^b*2^(q*b/3)<=3*2^(b*(#A+#C-(r+s))):=zy h4 (by positivity);exact h50 (Q ⟨ld,q,h0,h5⟩)
  have h6:vk A C M*4^q<=((n^2+1)*(r+s)*2^(#A+#C-d))*4^q:=by
   calc vk A C M*4^q<=T1+T2:=hw
    _<=n^2*T2+T2:=Nat.add_le_add_right hlt.le T2
    _=((n^2+1)*(r+s)*2^(#A+#C-d))*4^q:=by dsimp only[T2];ring
  have h7:vk A C M<=(n^2+1)*(r+s)*2^(#A+#C-d):=zy h6 (by positivity);have h34:r+s<=n:=by have : r<=#A:=qk (y9);have : s<=#C:=qk (y9);omega
  have h8:(n^2+1)*(r+s)<=2*n^3:=by
   have : n^2+1<=2*n^2:=by nlinarith only[hn6]
   calc (n^2+1)*(r+s)<=(2*n^2)*n:=wz this h34
    _=2*n^3:=by ring
  exact h7.trans (yd h8)
have ad:∑M∈w,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=by
  have h56:∀M∈w,(vk A C M)^b*2^(b/3)<=2^(b*(#A+#C)):=by
   intro M I;obtain⟨ao,_⟩:=J I;obtain⟨P,la⟩:=J ao;obtain⟨q,_,h85,hw⟩:=T M P;have hMne:M.Nonempty:=nonempty_iff_ne_empty.mpr (w4.mp (qa P).1).1;have hU0:x M=∅:=jy.mp (by omega);have hW0:y M=∅:=jy.mp (by omega);have Y:G M=M:=by dsimp only[G];rw[hU0,hW0,k2,k2];exact k3.mpr (q8 (w4.mp (qa P).1).2)
   have hν1 : 1<=q:=h85 (by rwa [Y]);rw[la,Nat.sub_zero,zero_mul,mul_zero,add_zero] at hw;have hp:=y1 hw b;rw[mul_pow,mul_pow,←yg,←yg,←yg,z3 (#A+#C) b] at hp;have lh:(vk A C M)^b*2^(q*b/3)*4^(q*b)<=2^(b*(#A+#C))*4^(q*b):=by
    calc (vk A C M)^b*2^(q*b/3)*4^(q*b)=((vk A C M)^b*4^(q*b))*2^(q*b/3):=by ring
     _<=(3^(q*b)*2^(b*(#A+#C)))*2^(q*b/3):=yd hp
     _=2^(b*(#A+#C))*(3^(q*b)*2^(q*b/3)):=by ring
     _<=2^(b*(#A+#C))*4^(q*b):=ye (rl (q*b))
   have hi:=zy lh (by positivity);have hb3:b/3<=q*b/3:=zb (Nat.le_mul_of_pos_left b hν1);exact (ye (y8 hb3)).trans hi
  have h57:#w<=2^(n/100):=by
   have l0:w⊆(O (A×ˢC)).filter λM=>#M<=2*d:=by intro M I;obtain⟨ao,li⟩:=J I;exact Q ⟨(w4.mp (qa (J ao).1).1).2,li⟩
   exact (qk l0).trans ((hh (A×ˢC) (2*d)).trans
    ((zn _ (by positivity)).trans hB2))
  have lh:(∑M∈w,(vk A C M)^b)*2^(b/3)<=2^(n/100+b*(#A+#C)):=by
   rw[wi,yf]
   calc ∑M∈w,(vk A C M)^b*2^(b/3)<=∑_M∈w,2^(b*(#A+#C)):=qm h56
    _=#w*2^(b*(#A+#C)):=by rw[qp,y7]
    _<=2^(n/100)*2^(b*(#A+#C)):=yd h57
  have h58:(∑M∈w,(vk A C M)^b)*2^(b/3)<=2^(b*(#A+#C)- n/100-4)*2^(b/3):=by
   rw[←yf];have lf:n/100+b*(#A+#C)<=(b*(#A+#C)- n/100-4)+b/3:=by have : b*2<=b*(#A+#C):=wy b (by omega);omega
   exact lh.trans (y8 lf)
  exact zy h58 (by positivity)
have ae:∑M∈i,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=by
  have h79:∑M∈i,(vk A C M)^b =∑e∈yp (n^2+1),∑M∈i.filter (λM=>#M=e),(vk A C M)^b:=by rw[←qz (g:=Finset.card) (t:=yp (n^2+1))];intro M I;have li:#M<=n^2:=(zu M);exact w7.mpr (z1 li)
  have h19:∀e∈yp (n^2+1),(∑M∈i.filter (λM=>#M=e),(vk A C M)^b)*((n^2+1)*2^(n/100+4))<=2^(b*(#A+#C)):=by
   intro e _;by_cases he:2*d < e
   . have he1:1<=e:=by omega
     have lj:∀M∈i.filter (λM=>#M=e),(vk A C M)^b*2^(e*(n/(24*d))+n/100+5)<=2^(b*(#A+#C)):=by
      intro M I;obtain⟨lo,ap⟩:=J I;obtain⟨ao,_⟩:=J lo;obtain⟨P,la⟩:=J ao;obtain⟨q,h0,_,hw⟩:=T M P;have hU0:x M=∅:=jy.mp (by omega);have hW0:y M=∅:=jy.mp (by omega);have Y:G M=M:=by dsimp only[G];rw[hU0,hW0,k2,k2];exact k3.mpr (q8 (w4.mp (qa P).1).2)
      rw[Y,ap] at h0;rw[la,Nat.sub_zero,zero_mul,mul_zero,add_zero] at hw;have hp:=y1 hw b;rw[mul_pow,mul_pow,←yg,←yg,←yg,z3 (#A+#C) b] at hp;have lh:(vk A C M)^b*2^(q*b/3)*4^(q*b)<=2^(b*(#A+#C))*4^(q*b):=by
       calc (vk A C M)^b*2^(q*b/3)*4^(q*b)=((vk A C M)^b*4^(q*b))*2^(q*b/3):=by ring
        _<=(3^(q*b)*2^(b*(#A+#C)))*2^(q*b/3):=yd hp
        _=2^(b*(#A+#C))*(3^(q*b)*2^(q*b/3)):=by ring
        _<=2^(b*(#A+#C))*4^(q*b):=ye (rl (q*b))
      have hi:=zy lh (by positivity);exact (ye (y8 (l3 e q he h0))).trans hi
     have h37:#(i.filter (λM=>#M=e))<=n^(2*e):=by
      have l0:i.filter (λM=>#M=e)⊆(A×ˢC).powersetCard e:=by
       intro M I;obtain⟨lo,ap⟩:=J I;exact w8.mpr
        ⟨q8 (w4.mp (qa (J (J lo).1).1).1).2,ap⟩
      exact (qk l0).trans (l4 (A×ˢC) e)
     have av:n^(2*e)*((n^2+1)*2^(n/100+4))<=2^(e*(n/(24*d))+n/100+5):=by
      have h80:n^2+1<=2*n^2:=by nlinarith only[hn6]
      have lk:n^(4*e)<=2^(e*(n/(24*d))):=by
       calc n^(4*e)=(n^4)^e:=by rw[←yg]
        _<=(2^(n/(24*d)))^e:=y1 hB3 e
        _=2^(e*(n/(24*d))):=by rw[←yg,z3]
      have h22:n^(2*e)*n^2<=n^(4*e):=by rw[←yf];exact y0 (by omega) (by omega)
      calc n^(2*e)*((n^2+1)*2^(n/100+4))<=n^(2*e)*((2*n^2)*2^(n/100+4)):=by gcongr
       _=(n^(2*e)*n^2)*(2*2^(n/100+4)):=by ring
       _<=n^(4*e)*2^(n/100+5):=by
        rw[show n/100+5=(n/100+4)+1 by omega,pow_succ' 2 (n/100+4)]
        exact yd h22
       _<=2^(e*(n/(24*d)))*2^(n/100+5):=yd lk
       _=2^(e*(n/(24*d))+n/100+5):=by rw[←yf,add_assoc]
     have hS1:(∑M∈i.filter (λM=>#M=e),(vk A C M)^b)*2^(e*(n/(24*d))+n/100+5)<=n^(2*e)*2^(b*(#A+#C)):=by
      rw[wi]
      calc ∑M∈i.filter (λM=>#M=e),(vk A C M)^b*2^(e*(n/(24*d))+n/100+5)<=∑_M∈i.filter (λM=>#M=e),2^(b*(#A+#C)):=qm lj
       _=#(i.filter (λM=>#M=e))*2^(b*(#A+#C)):=by rw[qp,y7]
       _<=n^(2*e)*2^(b*(#A+#C)):=yd h37
     have hS2:(∑M∈i.filter (λM=>#M=e),(vk A C M)^b)*((n^2+1)*2^(n/100+4))*n^(2*e)<=2^(b*(#A+#C))*n^(2*e):=by
      calc (∑M∈i.filter (λM=>#M=e),(vk A C M)^b)*((n^2+1)*2^(n/100+4))*n^(2*e)=(∑M∈i.filter (λM=>#M=e),(vk A C M)^b)*(n^(2*e)*((n^2+1)*2^(n/100+4))):=by ring
       _<=(∑M∈i.filter (λM=>#M=e),(vk A C M)^b)*2^(e*(n/(24*d))+n/100+5):=ye av
       _<=n^(2*e)*2^(b*(#A+#C)):=hS1
       _=2^(b*(#A+#C))*n^(2*e):=by ring
     exact zy hS2 (by positivity)
   . have af:i.filter (λM=>#M=e)=∅:=by
      rw[zf];intro M I;obtain⟨lo,ap⟩:=J I;exact he (ap ▸ (J lo).2)
     rw[af,jx,zero_mul];exact zo _
  have a1:(∑M∈i,(vk A C M)^b)*((n^2+1)*2^(n/100+4))<=(n^2+1)*2^(b*(#A+#C)):=by
   rw[h79,wi]
   calc _<=∑_e∈yp (n^2+1),2^(b*(#A+#C)):=qm h19
    _=(n^2+1)*2^(b*(#A+#C)):=by rw[qp,wr,y7]
  have h59:(∑M∈i,(vk A C M)^b)*2^(n/100+4)<=2^(b*(#A+#C)):=by
   have : (n^2+1)*((∑M∈i,(vk A C M)^b)*2^(n/100+4))<=(n^2+1)*2^(b*(#A+#C)):=by linarith only[a1]
   exact ka this (by positivity)
  have h20:b*(#A+#C)- n/100-4+(n/100+4)=b*(#A+#C):=by have : b*2<=b*(#A+#C):=wy b (by omega);omega
  have h60:(∑M∈i,(vk A C M)^b)*2^(n/100+4)<=2^(b*(#A+#C)- n/100-4)*2^(n/100+4):=by rw[←yf,h20];exact h59
  exact zy h60 (by positivity)
let z:=(O A×ˢO C).filter λp =>
  0 < #(p.1)+#(p.2)/\#(p.1)+#(p.2) < d/2
have lu:∀r s:ℕ,#(z.filter λp=>#(p.1)=r/\#(p.2)=s)<=2^((n/200)*(r+s)):=by
  intro r s;have l0:z.filter (λp=>#(p.1)=r/\#(p.2)=s)⊆A.powersetCard r×ˢC.powersetCard s:=by intro⟨U,W⟩ hp;obtain⟨hd,hr,hs⟩:=J hp;obtain⟨hP,_⟩:=J hd;obtain⟨hU,hW⟩:=q6 hP;exact q7 ⟨w8.mpr ⟨q8 hU,hr⟩,w8.mpr ⟨q8 hW,hs⟩⟩
  have hch:∀N k:ℕ,N.choose k<=N^k:=λN k=>by
   have lz:N.choose k*k.factorial=N.descFactorial k:=(Nat.mul_comm _ _).trans (zq _ _).symm
   calc N.choose k<=N.choose k*k.factorial:=zn _ (jq k)
    _=N.descFactorial k:=lz
    _<=N^k:=jb _ _
  calc #(z.filter λp=>#(p.1)=r/\#(p.2)=s)<=#(A.powersetCard r×ˢC.powersetCard s):=qk l0
   _=(#A).choose r*(#C).choose s:=by rw[qn,wp,wp]
   _<=#A^r*#C^s:=wz (hch _ _) (hch _ _)
   _<=n^r*n^s:=wz (y1 l7 r) (y1 lx s)
   _=n^(r+s):=by rw[←yf]
   _<=(2^(n/200))^(r+s):=y1 ly (r+s)
   _=2^((n/200)*(r+s)):=by rw[←yg]
have hz:∀U W:l n,U⊆A->W⊆C->#((O ((A×ˢC)\((A\U)×ˢ(C\W)))))<=2^((435*n/1000)*(#U+#W)):=by
  intro U W hU hW;rw[qo];apply y8;have l0:(A×ˢC)\((A\U)×ˢ(C\W))⊆(U×ˢC)∪(A×ˢW):=by
   intro⟨a,c⟩ hac;obtain⟨hAC,h86⟩:=qa hac;obtain⟨ha,hc⟩:=q6 hAC;by_cases haU:a∈U
   . exact yb (q7 ⟨haU,hc⟩)
   . apply qf;refine q7 ⟨ha,?_⟩;by_contra hcW;exact h86 (q7 ⟨qb ⟨ha,haU⟩,qb ⟨hc,hcW⟩⟩)
  calc #((A×ˢC)\((A\U)×ˢ(C\W)))<=#((U×ˢC)∪(A×ˢW)):=qk l0
   _<=#(U×ˢC)+#(A×ˢW):=qr _ _
   _=#U*#C+#A*#W:=by rw[qn,qn]
   _<=#U*(435*n/1000)+(435*n/1000)*#W:=z0 (ye a6) (yd a5)
   _=(435*n/1000)*(#U+#W):=by ring
have h21:∀t:ℕ,1<=t->t<=#A+#C->(n/200)*t+(435*n/1000)*t+b*(#A+#C-t)+4*n/100 <=b*(#A+#C):=by
  intro t ht1 h87;have h1:n/200+435*n/1000+4*n/100<=b:=by omega
  have h2:(n/200+435*n/1000)*t+4*n/100<=b*t:=by
   calc (n/200+435*n/1000)*t+4*n/100<=(n/200+435*n/1000)*t+(4*n/100)*t:=za (zn _ ht1) _
    _=(n/200+435*n/1000+4*n/100)*t:=by ring
    _<=b*t:=wx t h1
  have h3:b*(#A+#C-t)+b*t=b*(#A+#C):=by rw[←mul_add,ja h87]
  linarith only[h2,h3]
have hf:∀(Msub:Finset (q0 n)) (K:ℕ),K*(n+1)^4<=2^(n/100)->(∀M∈Msub,(x M,y M)∈z)->(∀(r s:ℕ) (U W:l n),(U,W)∈z->#U=r->#W=s->∑M∈Msub.filter (λM=>(x M,y M)=(U,W)),(vk A C M)^b <=3*K*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))))->∑M∈Msub,(vk A C M)^b<=2^(b*(#A+#C)- n/100-4):=by
  intro Msub K hKB h27 a8;rw[←qz h27];have h23:∀p∈z,(#(p.1),#(p.2))∈yp (n+1)×ˢyp (n+1):=by intro⟨U,W⟩ hp;obtain⟨hP,_,_⟩:=J hp;have hUc:#U<=n:=(qk (q8 (q6 hP).1)).trans l7;have hWc:#W<=n:=(qk (q8 (q6 hP).2)).trans lx;exact q7 ⟨w7.mpr (z1 hUc),w7.mpr (z1 hWc)⟩
  rw[←qz h23];have ag:∀rs∈yp (n+1)×ˢyp (n+1),(∑p∈z.filter (λp=>(#(p.1),#(p.2))=rs),∑M∈Msub.filter (λM=>(x M,y M)=p),(vk A C M)^b)<=3*K*2^(b*(#A+#C)- 4*n/100):=by
   intro⟨r,s⟩ _;by_cases hrs:1<=r+s/\r+s<=#A+#C
   . have aw:#(z.filter (λp=>(#(p.1),#(p.2))=(r,s)))<=
      2^((n/200)*(r+s)):=by
      have hg:z.filter (λp=>(#(p.1),#(p.2))=(r,s))=z.filter (λp=>#(p.1)=r/\#(p.2)=s):=by ext p;simp[Prod.mk.injEq]
      rw[hg];exact lu r s
     have h24:(n/200)*(r+s)+((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))<=b*(#A+#C)- 4*n/100:=by
      have:=h21 (r+s) hrs.1 hrs.2;omega
     calc _<=∑_p∈z.filter (λp=>(#(p.1),#(p.2))=(r,s)),3*K*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))):=by apply qm;intro⟨U,W⟩ hp;obtain⟨hd,hce⟩:=J hp;simp only[yx] at hce;exact a8 r s U W hd hce.1 hce.2
      _=#(z.filter (λp=>(#(p.1),#(p.2))=(r,s)))*(3*K*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=by rw[qp,y7]
      _<=2^((n/200)*(r+s))*(3*K*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=yd aw
      _=3*K*2^((n/200)*(r+s)+((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=by rw[yf];ring
      _<=3*K*2^(b*(#A+#C)- 4*n/100):=ye (y8 h24)
   . have af:z.filter (λp=>(#(p.1),#(p.2))=(r,s))=∅:=by
      rw[zf];intro⟨U,W⟩ hp;obtain⟨hd,b3⟩:=J hp;simp only[yx] at b3;obtain⟨hP,hq,_⟩:=J hd;dsimp only at hq;have hUc:#U<=#A:=qk (q8 (q6 hP).1);have hWc:#W<=#C:=qk (q8 (q6 hP).2);exact hrs ⟨by omega,by omega⟩
     rw[af,jx];exact zo _
  calc _<=∑_rs∈yp (n+1)×ˢyp (n+1),3*K*2^(b*(#A+#C)- 4*n/100):=qm ag
   _=(n+1)^2*(3*K*2^(b*(#A+#C)- 4*n/100)):=by rw[qp,qn,wr,y7,←sq]
   _<=(K*(n+1)^4)*2^(b*(#A+#C)- 4*n/100):=by
    have h3le:3*(n+1)^2<=(n+1)^4:=by
     have h81:3<=(n+1)^2:=by nlinarith only[hn6]
     nlinarith only[h81,kn (n+1)]
    calc (n+1)^2*(3*K*2^(b*(#A+#C)- 4*n/100))=(3*(n+1)^2)*K*2^(b*(#A+#C)- 4*n/100):=by ring
     _<=(n+1)^4*K*2^(b*(#A+#C)- 4*n/100):=by gcongr
     _=(K*(n+1)^4)*2^(b*(#A+#C)- 4*n/100):=by ring
   _<=2^(n/100)*2^(b*(#A+#C)- 4*n/100):=yd hKB
   _=2^(n/100+(b*(#A+#C)- 4*n/100)):=by rw[←yf]
   _<=2^(b*(#A+#C)- n/100-4):=by apply y8;have : b*2<=b*(#A+#C):=wy b (by omega);omega
have ah:∑M∈H,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=by
  apply hf H ((2*d+1)*(n^2)^(2*d)) hB2
  . intro M I;obtain⟨hv,_⟩:=J I;obtain⟨hq,_⟩:=J hv;obtain⟨P,l6⟩:=J hq;obtain⟨_,_,_,_,_,_,a9⟩:=hn M P;exact Q ⟨q7
     ⟨q9 (y9),q9 (y9)⟩,l6,a9⟩
  . intro r s U W hd hr hs;have l1:U⊆A:=q8 (q6 (J hd).1).1;have l2:W⊆C:=q8 (q6 (J hd).1).2;let h9:=H.filter (λM=>(x M,y M)=(U,W));have ai:#h9 <=((2*d+1)*(n^2)^(2*d))*2^((435*n/1000)*(r+s)):=by
     let ht:=(O ((A\U)×ˢ(C\W))).filter λS=>#S<=2*d;let V:=(O ((A×ˢC)\((A\U)×ˢ(C\W))));let φ : q0 n->q0 n × q0 n:=
      λM=>(M∩((A\U)×ˢ(C\W)),M\((A\U)×ˢ(C\W)))
     have l5:∀M∈h9,φ M∈ht×ˢV:=by
      intro M I;obtain⟨b4,D⟩:=J I;simp only[yx] at D;obtain⟨hv,h106⟩:=J b4;have ll:M⊆A×ˢC:=q8 (w4.mp (qa (J (J hv).1).1).1).2;have Y:M∩((A\U)×ˢ(C\W))=G M:=by dsimp only[G];rw[D.1,D.2]
      exact q7
       ⟨Q ⟨q9 z9,by dsimp only[φ];rwa [Y]⟩,q9 (ji ll (j8 _))⟩
     have lm:Set.InjOn φ ↑h9:=by intro lp _ lq _ hg;simp only[φ,yx] at hg;rw[←jw lp ((A\U)×ˢ(C\W)),←jw lq ((A\U)×ˢ(C\W)),hg.1,hg.2]
     calc #h9<=#(ht×ˢV):=qy φ l5 lm
      _=#ht*#V:=qn _ _
      _<=((2*d+1)*(n^2)^(2*d))*2^((435*n/1000)*(r+s)):=by rw[←hr,←hs];exact wz (hh _ (2*d)) (hz U W l1 l2)
    calc ∑M∈h9,(vk A C M)^b<=∑_M∈h9,3*2^(b*(#A+#C-(r+s))):=by apply qm;intro M I;obtain⟨b4,D⟩:=J I;simp only[yx] at D;obtain⟨_,q,_,hx⟩:=J (J b4).1;rw[D.1,D.2,hr,hs] at hx;exact (zn _ (by positivity)).trans hx
     _=#h9*(3*2^(b*(#A+#C-(r+s)))):=by rw[qp,y7]
     _<=(((2*d+1)*(n^2)^(2*d))*2^((435*n/1000)*(r+s)))*(3*2^(b*(#A+#C-(r+s)))):=yd ai
     _=3*((2*d+1)*(n^2)^(2*d))*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))):=by rw[yf];ring
have aj:∑M∈F,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=by
  apply hf F 1 (by simpa using ym (Nat.le_mul_of_pos_left _ (by positivity)) hB2)
  . intro M I;obtain⟨hv,_⟩:=J I;obtain⟨hq,_⟩:=J hv;obtain⟨P,l6⟩:=J hq;obtain⟨_,_,_,_,_,_,a9⟩:=hn M P;exact Q ⟨q7
     ⟨q9 (y9),q9 (y9)⟩,l6,a9⟩
  . intro r s U W hd hr hs;have l1:U⊆A:=q8 (q6 (J hd).1).1;have l2:W⊆C:=q8 (q6 (J hd).1).2;let h9:=F.filter (λM=>(x M,y M)=(U,W));have h42:∑M∈h9,(vk A C M)^b =∑e∈yp (n^2+1),∑M∈h9.filter (λM=>#(G M)=e),(vk A C M)^b:=by
     rw[←qz (g:=λM=>#(G M)) (t:=yp (n^2+1))];intro M _;have li:#(G M)<=n^2:=(zu _);exact w7.mpr (z1 li)
    have ax:∀e∈yp (n^2+1),(∑M∈h9.filter (λM=>#(G M)=e),(vk A C M)^b)*(n^2+1)<=3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))):=by
     intro e _;by_cases he:2*d < e
     . have he1:1<=e:=by omega
       let R:=h9.filter (λM=>#(G M)=e);have a2:#R<=n^(2*e)*2^((435*n/1000)*(r+s)):=by
        let ht:=((A\U)×ˢ(C\W)).powersetCard e;let V:=(O ((A×ˢC)\((A\U)×ˢ(C\W))));let φ : q0 n->q0 n × q0 n:=
         λM=>(M∩((A\U)×ˢ(C\W)),M\((A\U)×ˢ(C\W)))
        have l5:∀M∈R,φ M∈ht×ˢV:=by
         intro M I;obtain⟨lr,hre⟩:=J I;obtain⟨be,D⟩:=J lr;simp only[yx] at D;obtain⟨hv,_⟩:=J be;have ll:M⊆A×ˢC:=q8 (w4.mp (qa (J (J hv).1).1).1).2;have Y:M∩((A\U)×ˢ(C\W))=G M:=by dsimp only[G];rw[D.1,D.2]
         exact q7
          ⟨w8.mpr ⟨z9,by dsimp only[φ];rwa [Y]⟩,q9 (ji ll (j8 _))⟩
        have lm:Set.InjOn φ ↑R:=by intro lp _ lq _ hg;simp only[φ,yx] at hg;rw[←jw lp ((A\U)×ˢ(C\W)),←jw lq ((A\U)×ˢ(C\W)),hg.1,hg.2]
        calc #R<=#(ht×ˢV):=qy φ l5 lm
         _=#ht*#V:=qn _ _
         _<=n^(2*e)*2^((435*n/1000)*(r+s)):=by rw[←hr,←hs];exact wz (l4 _ e) (hz U W l1 l2)
       have lj:∀M∈R,(vk A C M)^b*2^(e*(n/(24*d))+n/100+5)<=3*2^(b*(#A+#C-(r+s))):=by intro M I;obtain⟨lr,hre⟩:=J I;obtain⟨be,D⟩:=J lr;simp only[yx] at D;obtain⟨_,q,h0,hx⟩:=J (J be).1;rw[hre] at h0;rw[D.1,D.2,hr,hs] at hx;exact (ye (y8 (l3 e q he h0))).trans hx
       have av:n^(2*e)*(n^2+1)<=2^(e*(n/(24*d))+n/100+5):=by
        have h80:n^2+1<=2*n^2:=by nlinarith only[hn6]
        have lk:n^(4*e)<=2^(e*(n/(24*d))):=by
         calc n^(4*e)=(n^4)^e:=by rw[←yg]
          _<=(2^(n/(24*d)))^e:=y1 hB3 e
          _=2^(e*(n/(24*d))):=by rw[←yg,z3]
        have h22:n^(2*e)*n^2<=n^(4*e):=by rw[←yf];exact y0 (by omega) (by omega)
        calc n^(2*e)*(n^2+1)<=n^(2*e)*(2*n^2):=by gcongr
         _=(n^(2*e)*n^2)*2:=by ring
         _<=n^(4*e)*2^(n/100+5):=wz h22 (by rw[←pow_one 2];exact y8 (by omega))
         _<=2^(e*(n/(24*d)))*2^(n/100+5):=yd lk
         _=2^(e*(n/(24*d))+n/100+5):=by rw[←yf,add_assoc]
       have hS1:(∑M∈R,(vk A C M)^b)*2^(e*(n/(24*d))+n/100+5)<=n^(2*e)*(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=by
        rw[wi]
        calc ∑M∈R,(vk A C M)^b*2^(e*(n/(24*d))+n/100+5)<=∑_M∈R,3*2^(b*(#A+#C-(r+s))):=qm lj
         _=#R*(3*2^(b*(#A+#C-(r+s)))):=by rw[qp,y7]
         _<=(n^(2*e)*2^((435*n/1000)*(r+s)))*(3*2^(b*(#A+#C-(r+s)))):=yd a2
         _=n^(2*e)*(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=by rw[yf];ring
       have hS2:(∑M∈R,(vk A C M)^b)*(n^2+1)*n^(2*e)<=(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))))*n^(2*e):=by
        calc (∑M∈R,(vk A C M)^b)*(n^2+1)*n^(2*e)=(∑M∈R,(vk A C M)^b)*(n^(2*e)*(n^2+1)):=by ring
         _<=(∑M∈R,(vk A C M)^b)*2^(e*(n/(24*d))+n/100+5):=ye av
         _<=n^(2*e)*(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=hS1
         _=(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))))*n^(2*e):=by ring
       exact zy hS2 (by positivity)
     . have af:h9.filter (λM=>#(G M)=e)=∅:=by
        rw[zf];intro M I;obtain⟨lr,hre⟩:=J I;exact he (hre ▸ (J (J lr).1).2)
       rw[af,jx,zero_mul];exact zo _
    have a1:(∑M∈h9,(vk A C M)^b)*(n^2+1)<=(n^2+1)*(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=by
     rw[h42,wi]
     calc _<=∑_e∈yp (n^2+1),3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s))):=qm ax
      _=(n^2+1)*(3*1*2^((435*n/1000)*(r+s)+b*(#A+#C-(r+s)))):=by rw[qp,wr,y7]
    rw[z3 (n^2+1)] at a1;exact zy a1 (by positivity)
have h2c:∑M∈X,(vk A C M)^b <=2^(b*(#A+#C)- n/100-4):=by
  by_cases ak:X.Nonempty
  ·
   obtain⟨lb,h68⟩:=ak;have al:d<=#A+#C:=by
    have hq:0 < #(x lb)+#(y lb):=(J (qa h68).1).2;by_cases hU:0 < #(x lb)
    . obtain⟨a,ha⟩:=k1.mp hU;have hda:=(J ha).2;have hleC:vt lb C a<=#C:=qk (y9);omega
    . have hW:0 < #(y lb):=by omega
      obtain⟨c,hc⟩:=k1.mp hW;have hdc:=(J hc).2;have hleA:vu lb A c<=#A:=qk (y9);omega
   have ay:#X <=(2^n*(n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2)):=by
    let Z:=(O A×ˢO C).filter λp =>
     (#A-#(p.1))+(#C-#(p.2)) < d/2
    let l9 (p:l n × l n):=
     X.filter λM=>#(M∩(p.1×ˢp.2))<=n*m
    have h63:X⊆Z.biUnion l9:=by intro M I;have P:M∈hb:=(J (qa I).1).1;obtain⟨j,o,hl,hu,hE,huv,_⟩:=hn M P;exact qh ⟨(j,o),Q ⟨q7 ⟨q9 hl,q9 hu⟩,huv⟩,Q ⟨I,hE⟩⟩
    have ln:#Z<=2^n:=by
     calc #Z<=#(O A×ˢO C):=qk (y9)
      _=2^(#A+#C):=by rw[qn,qo,qo,yf]
      _<=2^n:=y8 (by omega)
    have a3:∀p∈Z,#(l9 p)<=((n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2)):=by
     intro⟨j,o⟩ hp;obtain⟨hP,huv⟩:=J hp;have hl:j⊆A:=q8 (q6 hP).1;have hu:o⊆C:=q8 (q6 hP).2;have h82:#j<=#A:=qk hl;have h83:#o<=#C:=qk hu;let ht:=(O (j×ˢo)).filter λS=>#S<=n*m;let V:=(O ((A×ˢC)\(j×ˢo)));let φ : q0 n->q0 n × q0 n:=
      λM=>(M∩(j×ˢo),M\(j×ˢo))
     have l5:∀M∈l9 (j,o),φ M∈ht×ˢV:=by
      intro M I;obtain⟨h88,hE⟩:=J I;have ll:M⊆A×ˢC:=q8 (w4.mp (qa (J (qa h88).1).1).1).2;exact q7
       ⟨Q ⟨q9 z9,hE⟩,q9 (ji ll (j8 _))⟩
     have lm:Set.InjOn φ ↑(l9 (j,o)):=by intro lp _ lq _ hg;simp only[φ,yx] at hg;rw[←jw lp (j×ˢo),←jw lq (j×ˢo),hg.1,hg.2]
     have az:#A*#C-#j*#o<=(435*n/1000)*(d/2):=by
      let u:=#A-#j;let v:=#C-#o;have h84:#A*#C-#j*#o+u*v=u*#C+v*#A:=o7 #A #C #j #o h82 h83;have h1:u*#C+v*#A<=(435*n/1000)*(u+v):=by
       calc u*#C+v*#A<=u*(435*n/1000)+v*(435*n/1000):=z0 (wy u a6) (wy v a5)
        _=(435*n/1000)*(u+v):=by ring
      have h2:(435*n/1000)*(u+v)<=(435*n/1000)*(d/2):=ye huv.le;omega
     have h64:j×ˢo⊆A×ˢC:=product_subset_product hl hu;have h25:#V<=2^((435*n/1000)*(d/2)):=by rw[qo,qu h64,qn,qn];exact y8 az
     calc #(l9 (j,o))<=#(ht×ˢV):=qy φ l5 lm
      _=#ht*#V:=qn _ _
      _<=((n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2)):=wz (hh _ (n*m)) h25
    calc #X<=∑p∈Z,#(l9 p):=(qk h63).trans qq
     _<=∑_p∈Z,((n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2)):=qm a3
     _=#Z*(((n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2))):=by rw[qp,y7]
     _<=2^n*(((n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2))):=yd ln
     _=(2^n*(n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2)):=by ring
   have h43:n*d/100+(435*n/1000)*(d/2)+b*(#A+#C-d)<=b*(#A+#C)- n/100-4:=by
    have h1:b*(#A+#C-d)+b*d=b*(#A+#C):=by rw[←mul_add,ja al]
    have h2:n*d/100*100<=n*d:=y2 _ _;have h3:(435*n/1000)*1000<=435*n:=y2 _ _;have h4:(d/2)*2<=d:=y2 _ _;have h5:(435*n/1000)*(d/2)*2000<=435*n*d:=by
     calc (435*n/1000)*(d/2)*2000=((435*n/1000)*1000)*((d/2)*2):=by ring
      _<=(435*n)*d:=wz h3 h4
      _=435*n*d:=by ring
    have h6:47*n<=b*100:=by omega
    have h7:n*d/100+(435*n/1000)*(d/2)+n/100+4<=b*d:=by have h26:n/100*100<=n:=y2 _ _;nlinarith only[h2,h5,h6,h26,ab,hn6]
    omega
   calc ∑M∈X,(vk A C M)^b<=∑_M∈X,(2*n^3*2^(#A+#C-d))^b:=qm λM I=>y1 (ac M I) b
    _=#X*((2*n^3)^b*2^(b*(#A+#C-d))):=by rw[qp,y7,mul_pow,←yg,z3 (#A+#C-d) b]
    _<=((2^n*(n*m+1)*(n^2)^(n*m))*2^((435*n/1000)*(d/2)))*((2*n^3)^n*2^(b*(#A+#C-d))):=wz ay (yd (y0 (by positivity) a7))
    _=((2*n^3)^n*(2^n*(n*m+1)*(n^2)^(n*m)))*2^((435*n/1000)*(d/2)+b*(#A+#C-d)):=by rw[yf];ring
    _<=2^(n*d/100)*2^((435*n/1000)*(d/2)+b*(#A+#C-d)):=yd hB4
    _=2^(n*d/100+(435*n/1000)*(d/2)+b*(#A+#C-d)):=by rw[←yf,add_assoc]
    _<=2^(b*(#A+#C)- n/100-4):=y8 h43
  . rw[not_nonempty_iff_eq_empty.mp ak,jx];exact zo _
have a4:l8⊆hm∪(w∪(i∪(H∪(F∪X)))):=by
  intro M I;by_cases h1:M∈hm
  . exact yb h1
  . apply qf;have P:M∈hb:=qb ⟨I,h1⟩;by_cases la:#(x M)+#(y M)=0
    . have h44:M∈M2a:=Q ⟨P,la⟩;by_cases am:#M<=2*d
      . exact yb (Q ⟨h44,am⟩)
      . apply qf;exact yb (Q ⟨h44,yn am⟩)
    . apply qf;apply qf;have ld:M∈a0:=Q ⟨P,Nat.pos_of_ne_zero la⟩;by_cases hv:M∈M2b
      . by_cases am:#(G M)<=2*d
        . exact yb (Q ⟨hv,am⟩)
        . apply qf;exact yb (Q ⟨hv,yn am⟩)
      . apply qf;apply qf;exact qb ⟨ld,hv⟩
let E:=b*(#A+#C)- n/100;have hE4:4<=E:=by have : b*2<=b*(#A+#C):=wy b (by omega);omega
have b0:∑M∈l8,(vk A C M)^b<=6*2^(E-4):=by
  have h1:=j4 (f:=λM=>(vk A C M)^b) a4 (λ_ _ _=>zo _);have h2:=o5 hm (w∪(i∪(H∪(F∪X))))
   (λM=>(vk A C M)^b)
  have h3:=o5 w (i∪(H∪(F∪X)))
   (λM=>(vk A C M)^b)
  have h4:=o5 i (H∪(F∪X))
   (λM=>(vk A C M)^b)
  have h5:=o5 H (F∪X)
   (λM=>(vk A C M)^b)
  have h6:=o5 F X
   (λM=>(vk A C M)^b)
  linarith only[h1,h2,h3,h4,h5,h6,h29,ad,ae,ah,aj,h2c]
calc ∑M∈l8,(vk A C M)^b<=6*2^(E-4):=b0
 _<=16*2^(E-4):=yd (by norm_num)
 _=2^(E-4+4):=by rw[yf];ring
 _=2^E:=by rw[ja hE4]}
lemma oc (K:ℕ): 3^K*2^(2*(K/5))<=4^K:=by{
let q:=K/5;let r:=K % 5;have f:K=5*q+r:=(Nat.div_add_mod K 5).symm;have e:3^5*2^2<=4^5:=by norm_num
have g:(3^5*2^2)^q<=(4^5)^q:=y1 e q;have i:3^r<=4^r:=y1 (by norm_num) r;have d:=wz g i;rw[mul_pow,←yg,←yg,←yg] at d
calc 3^K*2^(2*q)=3^(5*q+r)*2^(2*q):=by rw[f]
 _=3^(5*q)*2^(2*q)*3^r:=by rw[yf];ring
 _<=4^(5*q)*4^r:=d
 _=4^(5*q+r):=by rw[←yf]
 _=4^K:=by rw[←f]}
lemma od (m:ℕ): (∑k∈(yp (m+1)).filter (λk=>k<=m/4\/m-m/4<=k),m.choose k)*2^(3*m/16)<=2*2^m:=by{
have v:(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)*2^(3*m/16)<=2^m:=by
 have i:=kz m;have e:=y1 i 4;rw[mul_pow,mul_pow,←yg,←yg,←yg,←yg] at e;have d:(16^4*2^3)^m<=(27^4)^m:=y1 (by norm_num) m;rw[mul_pow,←yg,←yg,←yg] at d;have f:16*(3*m/16)<=3*m:=Nat.mul_div_le (3*m) 16;have j:((∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)*2^(3*m/16))^16*27^(4*m)<=(2^m)^16*27^(4*m):=by
  rw[mul_pow,←yg]
  calc (∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^16 *2^(3*m/16*16)*27^(4*m)<=(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^16 *2^(3*m)*27^(4*m):=by have : 2^(3*m/16*16)<=2^(3*m):=y8 (by rw[z3];exact f);gcongr
   _=((∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^16 *27^(4*m))*2^(3*m):=by ring
   _<=(16^(4*m)*(2^m)^16)*2^(3*m):=by
    have hpow':(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)^16 *27^(4*m)<=16^(4*m)*(2^m)^16:=by simpa[z3 m 4] using e
    exact yd hpow'
   _=(2^m)^16*(16^(4*m)*2^(3*m)):=by ring
   _<=(2^m)^16*27^(4*m):=ye d
 have o:=zy j (by positivity);exact (Nat.pow_le_pow_iff_left (by norm_num:16≠0)).mp o
have j:(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)*2^(3*m/16)<=2^m:=by
 have i:=d0 m;have e:=y1 i 4;rw[mul_pow,mul_pow,←yg,←yg,←yg,←yg] at e;have d:(16^4*2^3)^m<=(27^4)^m:=y1 (by norm_num) m;rw[mul_pow,←yg,←yg,←yg] at d;have f:16*(3*m/16)<=3*m:=Nat.mul_div_le (3*m) 16;have h2':((∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)*2^(3*m/16))^16*27^(4*m)<=(2^m)^16*27^(4*m):=by
  rw[mul_pow,←yg]
  calc (∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)^16 *2^(3*m/16*16)*27^(4*m)<=(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)^16 *2^(3*m)*27^(4*m):=by have : 2^(3*m/16*16)<=2^(3*m):=y8 (by rw[z3];exact f);gcongr
   _=((∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)^16 *27^(4*m))*2^(3*m):=by ring
   _<=(16^(4*m)*(2^m)^16)*2^(3*m):=by
    have hpow':(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)^16 *27^(4*m)<=16^(4*m)*(2^m)^16:=by simpa[z3 m 4] using e
    exact yd hpow'
   _=(2^m)^16*(16^(4*m)*2^(3*m)):=by ring
   _<=(2^m)^16*27^(4*m):=ye d
 have o:=zy h2' (by positivity);exact (Nat.pow_le_pow_iff_left (by norm_num:16≠0)).mp o
have q:(yp (m+1)).filter (λk=>k<=m/4\/m-m/4<=k)⊆(yp (m+1)).filter (λk=>k<=m/4)∪(yp (m+1)).filter (λk=>m-m/4<=k):=by
 intro k w;obtain⟨t,g⟩:=J w;rcases g with x|u
 . exact yb (Q ⟨t,x⟩)
 . exact yc (Q ⟨t,u⟩)
have r:∑k∈(yp (m+1)).filter (λk=>k<=m/4\/m-m/4<=k),m.choose k <=(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)+(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k):=(j4 q (λ_ _ _=>zo _)).trans
 (o5 _ _ _)
calc _<=((∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)+(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k))*2^(3*m/16):=yd r
 _=(∑k∈(yp (m+1)).filter (λk=>k<=m/4),m.choose k)*2^(3*m/16)+(∑k∈(yp (m+1)).filter (λk=>m-m/4<=k),m.choose k)*2^(3*m/16):=by ring
 _<=2^m+2^m:=z0 v j
 _=2*2^m:=by ring}
lemma oe (m r d c:ℕ) (p:2<=r) (D:1<=d) (g:r^(d*r)<=(r-1)^(d*(r-1))*2^c): ∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k <=2^(c*m/(d*r)+c):=by{
let S:=∑k∈(yp (m+1)).filter (λk=>k<=m/r),m.choose k;have j:=ky m r (r-1) 1 (by norm_num) (by omega) (by omega);simp only[one_pow,mul_one,ja (by omega:1<=r)] at j;have u:S^(d*r)*(r-1)^(d*r*(m-m/r))<=(r^(d*r))^m:=by have o:=y1 j (d*r);rw[mul_pow,←yg (r-1),←yg r,z3 (m-m/r) (d*r),z3 m (d*r),yg r] at o;exact o
have v:(r^(d*r))^m<=(r-1)^(d*(r-1)*m)*2^(c*m):=by
 calc (r^(d*r))^m<=((r-1)^(d*(r-1))*2^c)^m:=y1 g m
  _=(r-1)^(d*(r-1)*m)*2^(c*m):=by rw[mul_pow,←yg,←yg]
have e:d*(r-1)*m<=d*r*(m-m/r):=by
 have i:r*(m/r)<=m:=Nat.mul_div_le m r;have h1':(r-1)*m<=r*(m-m/r):=by
  have q:m/r<=m:=zc m r;zify [q,show 1<=r by omega] at i ⊢
  nlinarith only[i]
 calc d*(r-1)*m=d*((r-1)*m):=by ring
  _<=d*(r*(m-m/r)):=wy d h1'
  _=d*r*(m-m/r):=by ring
have f:0 < (r-1)^(d*(r-1)*m):=Nat.pow_pos (by omega);have w:S^(d*r)*(r-1)^(d*(r-1)*m)<=2^(c*m)*(r-1)^(d*(r-1)*m):=by
 calc S^(d*r)*(r-1)^(d*(r-1)*m)<=S^(d*r)*(r-1)^(d*r*(m-m/r)):=ye (y0 (by omega) e)
  _<=(r^(d*r))^m:=u
  _<=(r-1)^(d*(r-1)*m)*2^(c*m):=v
  _=2^(c*m)*(r-1)^(d*(r-1)*m):=by ring
have x:S^(d*r)<=2^(c*m):=zy w f;have y:S^(d*r)<=(2^(c*m/(d*r)+c))^(d*r):=by
 rw[←yg];refine x.trans (y8 ?_);have z:c*m < (c*m/(d*r)+1)*(d*r):=by
  have:=zm (a:=c*m) (b:=d*r) (by positivity)
  linarith only[this]
 have t:1<=c\/c=0:=by omega
 rcases t with n|rfl
 . have : (c*m/(d*r)+1)*(d*r)<=(c*m/(d*r)+c)*(d*r):=
    yd (by omega)
   omega
 . simp
exact (Nat.pow_le_pow_iff_left (by positivity:d*r≠0)).mp y}
lemma og (r:ℕ) (k:2<=r): r^r<=(r-1)^(r-1)*(3*r):=by{
have j:(0:ℝ) < (r-1:ℕ):=by exact_mod_cast (by omega:0 < r-1)
have e:(((r:ℝ)/ ((r-1:ℕ):ℝ))^(r-1))<=3:=by
 have f:(r:ℝ)/ ((r-1:ℕ):ℝ)=1/((r-1:ℕ):ℝ)+1:=by
  have d:((r-1:ℕ):ℝ)+1=(r:ℝ):=by exact_mod_cast (ja (by omega:1<=r))
  field_simp;linarith only[d]
 rw[f]
 calc (1/((r-1:ℕ):ℝ)+1)^(r-1)<=(Real.exp (1/((r-1:ℕ):ℝ)))^(r-1):=pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  _=Real.exp (((r-1:ℕ):ℝ)*(1/((r-1:ℕ):ℝ))):=by rw[←Real.exp_nat_mul]
  _=Real.exp 1:=by congr 1;field_simp
  _<=3:=by linarith only[Real.exp_one_lt_d9]
have i:((r^(r-1):ℕ):ℝ)<=((3*(r-1)^(r-1):ℕ):ℝ):=by rw[div_pow,kj (by positivity)] at e;push_cast at e ⊢;linarith only[e]
have g:r^(r-1)<=3*(r-1)^(r-1):=by exact_mod_cast i
calc r^r=r^(r-1+1):=by congr 1;omega
 _=r^(r-1)*r:=pow_succ r (r-1)
 _<=(3*(r-1)^(r-1))*r:=wx r g
 _=(r-1)^(r-1)*(3*r):=by ring}
lemma oh (m:ℕ): ∑k∈(yp (m+1)).filter (λk=>k<=m/6),m.choose k<=2^(4*m/6+4):=oe m 6 1 4 (by norm_num) (by norm_num) (by norm_num)
lemma oi (m:ℕ): ∑k∈(yp (m+1)).filter (λk=>k<=m/92),m.choose k<=2^(8*m/92+8):=oe m 92 1 8 (by norm_num) (by norm_num) (by norm_num)
lemma oj (m:ℕ): ∑k∈(yp (m+1)).filter (λk=>k<=m/250),m.choose k<=2^(10*m/250+10):=by{
refine oe m 250 1 10 (by norm_num) (by norm_num) ?_
rw[one_mul,one_mul];exact (og 250 (by norm_num)).trans
 (ye (by norm_num:3*250<=2^10))}
lemma ol (m:ℕ): ∑k∈(yp (m+1)).filter (λk=>k<=m/100000),m.choose k <=2^(19*m/100000+19):=by{
refine oe m 100000 1 19 (by norm_num) (by norm_num) ?_
rw[one_mul,one_mul];exact (og 100000 (by norm_num)).trans
 (ye (by norm_num:3*100000<=2^19))}
inductive _zS126|mk
lemma om {α : Type*} [DecidableEq α] (S:Finset α) (L:ℕ): #((O S).filter λT=>#T<=L)=∑k∈(yp (#S+1)).filter (λk=>k<=L),(#S).choose k:=by{
rw[j0,←qz (g:=Finset.card)
 (t:=(yp (#S+1)).filter (λk=>k<=L))]
. apply wj rfl;intro k j;rw[qp,y7,mul_one,←wp k S]
  congr 1;ext T
  simp only[wa,wc,w8];have e:=(J j).2;exact⟨λ⟨⟨d,_⟩,hc⟩=>⟨d,hc⟩,λ⟨d,hc⟩=>⟨⟨d,hc ▸ e⟩,hc⟩⟩
. intro T d;obtain⟨f,i⟩:=J d;exact Q ⟨w7.mpr (z1 (qk (q8 f))),i⟩}
lemma oo {α : Type*} [DecidableEq α] (S:Finset α) {L N:ℕ} (e:#S<=N): #((O S).filter λT=>#T<=L)<=∑k∈(yp (N+1)).filter (λk=>k<=L),N.choose k:=by{
rw[om S L];have d:(yp (#S+1)).filter (λk=>k<=L)⊆(yp (N+1)).filter (λk=>k<=L):=by intro k f;obtain⟨g,i⟩:=J f;exact Q ⟨w7.mpr (by have:=w7.mp g;omega),i⟩
exact (qm λk _=>Nat.choose_le_choose k e).trans
 (j4 d λ_ _ _=>zo _)}
lemma oq {n:ℕ} (V:l n) (t:Fin 3): #((O V×ˢO V).filter λst =>
 (t=⟨0,by omega⟩->st.1⊆st.2)/\
 (t=⟨1,by omega⟩->st.2⊆st.1)/\
 (t=⟨2,by omega⟩->Disjoint st.1 st.2))<=3^#V:=by{
classical
let d:Bool × Bool:=if t.val=0 then (true,false) else if t.val=1 then (false,true) else (true,true);have o:∀st∈(O V×ˢO V).filter (λst =>
 (t=⟨0,by omega⟩->st.1⊆st.2)/\
 (t=⟨1,by omega⟩->st.2⊆st.1)/\
 (t=⟨2,by omega⟩->Disjoint st.1 st.2)),
 ∀v : {v:Fin n // v∈V},(decide (v.1∈st.1),decide (v.1∈st.2))≠d:=by
 intro⟨S,T⟩ a ⟨v,_⟩ j;obtain⟨_,b,c,D⟩:=J a;rcases t with ⟨tv,E⟩
 have f:=yk Prod.fst j;have i:=yk Prod.snd j;dsimp only[d] at f i;interval_cases tv
 . exact (of_decide_eq_false i) (b rfl (of_decide_eq_true f))
 . exact (of_decide_eq_false f) (c rfl (of_decide_eq_true i))
 . exact qv.mp (D rfl) (of_decide_eq_true f) (of_decide_eq_true i)
let g:l n × l n->({v:Fin n // v∈V}->{p:Bool × Bool // p≠d}):=
 λst v=>if h:(decide (v.1∈st.1),decide (v.1∈st.2))≠d then ⟨_,h⟩ else ⟨(false,false),by
  dsimp only[d];split_ifs<;>intro h<;>cases h⟩
have u:Set.InjOn g ↑((O V×ˢO V).filter λst =>
 (t=⟨0,by omega⟩->st.1⊆st.2)/\
 (t=⟨1,by omega⟩->st.2⊆st.1)/\
 (t=⟨2,by omega⟩->Disjoint st.1 st.2)):=by
 intro⟨w,x⟩ k ⟨y,z⟩ m j;have q:=q6 (J k).1;have r:=q6 (J m).1;have e:∀v∈V,(v∈w<->v∈y)/\(v∈x<->v∈z):=λv hv=>by
  have h:=yk Subtype.val (yl j ⟨v,hv⟩);dsimp only[g] at h;rw[dif_pos (o _ k ⟨v,hv⟩),dif_pos (o _ m ⟨v,hv⟩)] at h;exact⟨by rw[←decide_eq_decide];exact yk Prod.fst h,by rw[←decide_eq_decide];exact yk Prod.snd h⟩
 ext v
 . exact⟨λh=>(e v (q8 q.1 h)).1.mp h,
    λh=>(e v (q8 r.1 h)).1.mpr h⟩
 . exact⟨λh=>(e v (q8 q.2 h)).2.mp h,
    λh=>(e v (q8 r.2 h)).2.mpr h⟩
calc _<=#(yo:Finset ({v:Fin n // v∈V}->{p:Bool × Bool // p≠d})):=qy g (λ_ _=>ya) u
 _=(Fintype.card {p:Bool × Bool // p≠d})^#V:=by rw[wq,jn,zl]
 _=3^#V:=by
  congr 1
  rw[Fintype.card_subtype_compl,Fintype.card_prod,jo,Fintype.card_subtype_eq]}
lemma os {n:ℕ} (U V:l n) (M:q0 n) (Z:ry (λ_ _=>True) U M) (tag:Fin n × Fin n->Fin 3):
 let All:=wu (λ_ : {u:Fin n // u∈U}=>(O V))
 let r:=All.filter λf=>∀p∈M,
  ∀(a:p.1∈U) (b:p.2∈U),(tag p=⟨0,by omega⟩->f ⟨p.1,a⟩⊆f ⟨p.2,b⟩)/\(tag p=⟨1,by omega⟩->f ⟨p.2,b⟩⊆f ⟨p.1,a⟩)/\(tag p=⟨2,by omega⟩->Disjoint (f ⟨p.1,a⟩) (f ⟨p.2,b⟩));
 #r<=3^(#M*#V)*2^((#U-2*#M)*#V):=by
 classical
 intro All r;obtain⟨v,k⟩:=Z;dsimp only[r,All];induction M using Finset.induction_on generalizing U with
 |empty =>
  simp only[card_empty,zero_mul,pow_zero,one_mul]
  calc _<=#(wu (λ_ : {u:Fin n // u∈U}=>(O V))):=qk (y9)
   _=2^(#U*#V):=by rw[ww,prod_const,wq,zl,qo,←yg,z3 #V #U]
 |@insert p M' hp_not ih =>
  have N:=v p (j6 p M');have m:p.1∈U:=N.1;have o:p.2∈U:=N.2.1;have P:p.1≠p.2:=N.2.2.1;let U':=(U.erase p.1).erase p.2;have h0:#U'+2=#U:=by have G:p.2∈U.erase p.1:=w4.mpr ⟨P.symm,o⟩;have ha:=j1 G;have hb:=j1 m;dsimp only[U'];omega
  have i:U'⊆U:=(erase_subset _ _).trans (erase_subset _ _);have c:∀q∈M',q.1∈U'/\q.2∈U'/\q.1≠q.2/\True:=by intro q E;have D:=v q (j2 E);have S:p≠q:=λh=>hp_not (h ▸ E);have H:=k p (j6 p M') q (j2 E) S;exact⟨w4.mpr ⟨H.2.2.1.symm,w4.mpr ⟨H.1.symm,D.1⟩⟩,w4.mpr ⟨H.2.2.2.symm,w4.mpr ⟨H.2.1.symm,D.2.1⟩⟩,D.2.2.1,trivial⟩
  have y:∀q₁∈M',∀q₂∈M',q₁≠q₂->q₁.1≠q₂.1/\q₁.1≠q₂.2/\q₁.2≠q₂.1/\q₁.2≠q₂.2:=λq₁ h₁ q₂ h₂=>k q₁ (j2 h₁) q₂ (j2 h₂);have T:=ih U' c y;let g:=(O V×ˢO V).filter λst =>
   (tag p=⟨0,by omega⟩->st.1⊆st.2)/\
   (tag p=⟨1,by omega⟩->st.2⊆st.1)/\
   (tag p=⟨2,by omega⟩->Disjoint st.1 st.2)
  have j:#g<=3^#V:=oq V (tag p);let Good':=(wu (λ_ : {u:Fin n // u∈U'}=>(O V))).filter λf =>
   ∀q∈M',∀(d:q.1∈U') (e:q.2∈U'),(tag q=⟨0,by omega⟩->f ⟨q.1,d⟩⊆f ⟨q.2,e⟩)/\(tag q=⟨1,by omega⟩->f ⟨q.2,e⟩⊆f ⟨q.1,d⟩)/\(tag q=⟨2,by omega⟩->Disjoint (f ⟨q.1,d⟩) (f ⟨q.2,e⟩))
  let I (f : {u:Fin n // u∈U}->l n):
   (l n × l n)× ({u:Fin n // u∈U'}->l n):=
   ((f ⟨p.1,m⟩,f ⟨p.2,o⟩),λu=>f ⟨u.1,i u.2⟩)
  have K:∀f∈(wu (λ_ : {u:Fin n // u∈U}=>(O V))).filter (λf =>
   ∀q∈insert p M',∀(d:q.1∈U) (e:q.2∈U),(tag q=⟨0,by omega⟩->f ⟨q.1,d⟩⊆f ⟨q.2,e⟩)/\(tag q=⟨1,by omega⟩->f ⟨q.2,e⟩⊆f ⟨q.1,d⟩)/\(tag q=⟨2,by omega⟩->Disjoint (f ⟨q.1,d⟩) (f ⟨q.2,e⟩))),
   I f∈g×ˢGood':=by
   intro f hf;obtain⟨w,x⟩:=J hf;rw[wv] at w;refine q7 ⟨Q ⟨q7 ⟨w _,w _⟩,x p (j6 p M') m o⟩,Q ⟨wv.mpr λu=>w ⟨u.1,i u.2⟩,?_⟩⟩;intro q E d e;exact x q (j2 E) (i d) (i e)
  have R:Set.InjOn I ↑((wu (λ_ : {u:Fin n // u∈U}=>(O V))).filter (λf =>
   ∀q∈insert p M',∀(d:q.1∈U) (e:q.2∈U),(tag q=⟨0,by omega⟩->f ⟨q.1,d⟩⊆f ⟨q.2,e⟩)/\(tag q=⟨1,by omega⟩->f ⟨q.2,e⟩⊆f ⟨q.1,d⟩)/\(tag q=⟨2,by omega⟩->Disjoint (f ⟨q.1,d⟩) (f ⟨q.2,e⟩)))):=by
   intro h5 _ h6 _ L;simp only[I,yx] at L;obtain⟨⟨X,Y⟩,F⟩:=L
   funext ⟨u,hu⟩
   by_cases W:u=p.1
   . subst W;exact X
   . by_cases G:u=p.2
     . subst G;exact Y
     . have hu':u∈U':=w4.mpr ⟨G,w4.mpr ⟨W,hu⟩⟩;exact yl F ⟨u,hu'⟩
  have t:#((wu (λ_ : {u:Fin n // u∈U}=>(O V))).filter (λf =>
   ∀q∈insert p M',∀(d:q.1∈U) (e:q.2∈U),(tag q=⟨0,by omega⟩->f ⟨q.1,d⟩⊆f ⟨q.2,e⟩)/\(tag q=⟨1,by omega⟩->f ⟨q.2,e⟩⊆f ⟨q.1,d⟩)/\(tag q=⟨2,by omega⟩->Disjoint (f ⟨q.1,d⟩) (f ⟨q.2,e⟩))))<=
   #g*#Good':=by
   calc _<=#(g×ˢGood'):=qy I K R
    _=#g*#Good':=qn _ _
  rw[zd hp_not];have z:#U-2*(#M'+1)=#U' - 2*#M':=by omega
  rw[z,add_mul,one_mul,yf]
  calc _<=#g*#Good':=t
   _<=3^#V*(3^(#M'*#V)*2^((#U' - 2*#M')*#V)):=wz j T
   _=3^(#M'*#V)*3^#V*2^((#U' - 2*#M')*#V):=by ring
def ot {n:ℕ} (P:Rel n):Prop:=∃(L:Layering n) (S:q0 n),S⊆optionalPairs L/\P=relationFromLayers L S
open Classical in
lemma ou (n:ℕ): #((q1 n).filter λP=>ot P)<=q5 n:=by{
classical
have d:(q1 n).filter (λP=>ot P)⊆(yo:Finset (Layering n)).biUnion λL =>
 (O (optionalPairs L)).image (relationFromLayers L):=by
 intro P e;obtain⟨_,L,S,f,rfl⟩:=J e;exact qh ⟨L,qw L,qj ⟨S,q9 f,rfl⟩⟩
calc #((q1 n).filter λP=>ot P)<=∑L:Layering n,#((O (optionalPairs L)).image (relationFromLayers L)):=(qk d).trans qq
 _<=∑L:Layering n,#(O (optionalPairs L)):=qm λL _=>j7
 _=q5 n:=d5 n}
lemma ov {n:ℕ} {P:Rel n} (W:q4 P) {A B C:l n} (E:vf P A B C ∅) (w:∀a∈A,∀c∈C,P a c=true):ot P:=by{
classical
obtain⟨z,H,_,_,_,_⟩:=E;obtain⟨M,N,R,i,j,k,T,U,V⟩:=z;have e:∀x:Fin n,x∈A\/x∈B\/x∈C:=by
 intro x;by_contra X;have I:x∈(A∪B∪C)ᶜ:=qx.mpr λh=>by
  simp only[wf] at h;tauto
 rw[←H] at I;exact w0 x I
let L:Layering n:=λx =>
 if x∈A then ⟨0,by omega⟩ else if x∈B then ⟨1,by omega⟩ else ⟨2,by omega⟩
let S:=(optionalPairs L).filter λxy=>P xy.1 xy.2=true;refine⟨L,S,y9,?_⟩
funext x y
dsimp only[relationFromLayers];have b:∀u:Fin n,(L u).val=0<->u∈A:=by
 intro u;dsimp only[L];split_ifs with ha hb
 . exact⟨λ_=>ha,λ_=>rfl⟩
 . exact⟨λh=>yj h (by decide),λh=>yj h ha⟩
 . exact⟨λh=>yj h (by decide),λh=>yj h ha⟩
have p:∀u:Fin n,(L u).val=1<->u∈B:=by
 intro u;dsimp only[L];split_ifs with ha hb
 . exact⟨by simp,λh=>yj h (qv.mp M ha)⟩
 . simp[hb]
 . exact⟨by simp,λh=>yj h hb⟩
have D:∀u:Fin n,(L u).val=2<->u∈C:=by
 intro u;dsimp only[L];split_ifs with ha hb
 . exact⟨by simp,λh=>yj h (qv.mp R ha)⟩
 . exact⟨by simp,λh=>yj h (qv.mp N hb)⟩
 . rcases e u with h|h|h
   . exact yj h ha
   . exact yj h hb
   . simp[h]
have f:=b x;have F:=p x;have Y:=D x;have Z:=b y;have G:=p y;have g:=D y;apply z6.mpr;rw[decide_eq_true_iff];constructor
. intro d;by_cases K:x=y
  . exact yh K
  . rcases e x with m|o|q<;>rcases e y with r|t|v
    . exact yh (i x m y r d)
    . right;right
      refine Q ⟨Q ⟨ya,?_⟩,d⟩;rw[f.mpr m,G.mpr t]
    . right;left;exact⟨f.mpr m,g.mpr v⟩
    . exact yj (T x o y r) (by rw[d];decide)
    . exact yh (j x o y t d)
    . right;right
      refine Q ⟨Q ⟨ya,?_⟩,d⟩;rw[F.mpr o,g.mpr v]
    . exact yj (V x q y r) (by rw[d];decide)
    . exact yj (U x q y t) (by rw[d];decide)
    . exact yh (k x q y v d)
. rintro (rfl|⟨h0,h2⟩|hS)
  . exact W.1.1 x
  . exact w x (f.mp h0) y (g.mp h2)
  . exact (J hS).2}
def ow {n:ℕ} (P:Rel n):Rel n:=λu v=>P v u
lemma ox {n:ℕ} (P:Rel n):ow (ow P)=P:=rfl
lemma oy {n:ℕ} {P:Rel n} (hP:q4 P): q4 (ow P):=⟨⟨hP.1.1,λx y z hxy hyz=>hP.1.2 z y x hyz hxy⟩,λx y hxy hyx=>(hP.2 y x hxy hyx).symm⟩
lemma oz {n:ℕ} {P:Rel n} {A B C:l n} (hc:ve P A B C):ve (ow P) C B A:=⟨hc.2.1.symm,hc.1.symm,hc.2.2.1.symm,λu hu v hv h=>(hc.2.2.2.2.2.1 v hv u hu h).symm,λu hu v hv h=>(hc.2.2.2.2.1 v hv u hu h).symm,λu hu v hv h=>(hc.2.2.2.1 v hv u hu h).symm,λb hb c hc'=>hc.2.2.2.2.2.2.2.1 c hc' b hb,λa ha b hb=>hc.2.2.2.2.2.2.1 b hb a ha,λa ha c hc'=>hc.2.2.2.2.2.2.2.2 c hc' a ha⟩
lemma g0 {n:ℕ} {P:Rel n} {A B C Z:l n} (e:vf P A B C Z):vf (ow P) C B A Z:=by{
obtain⟨j,k,m,g,i,f⟩:=e;have d:C∪B∪A=A∪B∪C:=by ext x;simp[mem_union];tauto
refine⟨oz j,by rw[k,d],m,g,i,λz hz=>?_⟩
obtain⟨o,q,r⟩:=f z hz;exact⟨λh=>r (oz h),λh=>q (oz h),λh=>o (oz h)⟩}
def g1 {n:ℕ} (P:Rel n) (A B:l n):q0 n:=(A×ˢB).filter λp=>P p.1 p.2=true
def g2 {n:ℕ} (P:Rel n) (B C:l n):q0 n:=(B×ˢC).filter λp=>P p.1 p.2=true
def g3 {n:ℕ} (P:Rel n) (A C:l n):q0 n:=(A×ˢC).filter λp=>P p.1 p.2=false
lemma g4 {n:ℕ} {P:Rel n} (g:q4 P) (A B C:l n): g3 P A C⊆vq A B C (g1 P A B) (g2 P B C):=by
 intro⟨a,c⟩ e;obtain⟨f,d⟩:=J e;refine Q ⟨f,λb _ ⟨hab,hbc⟩=>?_⟩;have i:=(J hab).2;have j:=(J hbc).2;have k:=g.1.2 a b c i j;rw[k] at d;exact y5 d.symm
open Classical in
lemma g5 {n:ℕ} (A B C Z:l n) (hd he M_AC:q0 n): #((q1 n).filter λP =>
 q4 P/\vf P A B C Z/\
 g1 P A B=hd/\g2 P B C=he/\g3 P A C=M_AC)<=
 4^#Z*2^(#Z*n):=by{
classical
let hh:=(q1 n).filter λP =>
 q4 P/\vf P A B C Z/\
 g1 P A B=hd/\g2 P B C=he/\g3 P A C=M_AC
let e (P:Rel n) (z:Fin n):Fin 4:=
 if (∃a∈A,P z a=true)/\∀w∈A∪B∪C,P w z=false then ⟨0,by omega⟩
 else if (∃c∈C,P c z=true)/\∀w∈A∪B∪C,P z w=false then ⟨1,by omega⟩
 else if (∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false) then ⟨2,by omega⟩
 else ⟨3,by omega⟩
let p (P:Rel n) (zw : {z:Fin n // z∈Z} × Fin n):Bool:=
 let z:=zw.1.1;let w:=zw.2
 if w∈Z then P z w
 else if e P z=⟨0,by omega⟩ then P z w
 else if e P z=⟨1,by omega⟩ then P w z
 else if e P z=⟨2,by omega⟩ then if w∈C then P z w else P w z
 else if w∈A then P w z else P z w
let φ (P:Rel n):({z:Fin n // z∈Z}->Fin 4)× ({z:Fin n // z∈Z} × Fin n->Bool):=
 (λz=>e P z.1,p P)
have hj:Set.InjOn φ ↑hh:=by
 intro g ho f hp j;obtain⟨_,h7,R,hq,hr,hs⟩:=J ho;obtain⟨_,h8,h9,ht,hu,hv⟩:=J hp;simp only[φ,yx] at j;obtain⟨h3,K⟩:=j;have N:Z=(A∪B∪C)ᶜ:=R.2.1;have k:=R.1;have m:=h9.1;have S:∀z∈Z,∀w∈A∪B∪C,g z w=f z w/\g w z=f w z:=by
  intro z hz w hw;have hy:w∉Z:=by rw[N];exact notMem_compl.mpr hw
  have o:e g z=e f z:=yl h3 ⟨z,hz⟩;have d:p g (⟨z,hz⟩,w)=p f (⟨z,hz⟩,w):=yl K (⟨z,hz⟩,w);have hk:=vh h7 R hz;have hl:=vh h8 h9 hz;dsimp only[p] at d;simp only[hy,↓reduceIte,o] at d;have G:∀P:Rel n,(((∃a∈A,P z a=true)/\∀u∈A∪B∪C,P u z=false)\/((∃c∈C,P c z=true)/\∀u∈A∪B∪C,P z u=false)\/((∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀u∈A∪B,P z u=false)/\(∀c∈C,P c z=false))\/((∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\(∀u∈B∪C,P u z=false)/\(∀a∈A,P z a=false)))->(e P z=⟨0,by omega⟩->∀u∈A∪B∪C,P u z=false)/\(e P z=⟨1,by omega⟩->∀u∈A∪B∪C,P z u=false)/\(e P z=⟨2,by omega⟩->(∀u∈A∪B,P z u=false)/\(∀c∈C,P c z=false))/\(e P z=⟨3,by omega⟩->(∀u∈B∪C,P u z=false)/\(∀a∈A,P z a=false)):=by
   intro P h4;dsimp only[e];split_ifs with c0 c1 c2
   . refine⟨λ_=>c0.2,λh=>?_,λh=>?_,λh=>?_⟩<;>(injection h with h';omega)
   . refine⟨λh=>?_,λ_=>c1.2,λh=>?_,λh=>?_⟩<;>(injection h with h';omega)
   . refine⟨λh=>?_,λh=>?_,λ_=>⟨c2.2.2.1,c2.2.2.2⟩,λh=>?_⟩<;>(injection h with h';omega)
   . have c3:(∀u∈B∪C,P u z=false)/\(∀a∈A,P z a=false):=by
      rcases h4 with h|h|h|h
      . exact yj h c0
      . exact yj h c1
      . exact yj h c2
      . exact⟨h.2.2.1,h.2.2.2⟩
     refine⟨λh=>?_,λh=>?_,λh=>?_,λ_=>c3⟩<;>(injection h with h';omega)
  have H:=G g hk;have I:=G f hl;rcases i:e f z with ⟨tv,htv_lt⟩
  interval_cases tv
  . simp only[i,↓reduceIte] at d;exact⟨d,by rw[H.1 (o.trans i) w hw,I.1 i w hw]⟩
  . have D:(⟨1,htv_lt⟩: Fin 4)≠⟨0,by omega⟩:=by intro h;injection h with h';omega
    simp only[i,D,↓reduceIte] at d;exact⟨by rw[H.2.1 (o.trans i) w hw,I.2.1 i w hw],d⟩
  . have D:(⟨2,htv_lt⟩: Fin 4)≠⟨0,by omega⟩:=by intro h;injection h with h';omega
    have h0:(⟨2,htv_lt⟩: Fin 4)≠⟨1,by omega⟩:=by intro h;injection h with h';omega
    simp only[i,D,h0,↓reduceIte] at d;by_cases T:w∈C
    . simp only[T,↓reduceIte] at d;exact⟨d,by rw[(H.2.2.1 (o.trans i)).2 w T,(I.2.2.1 i).2 w T]⟩
    . simp only[T,↓reduceIte] at d;have hf:w∈A∪B:=by
       rcases qc hw with h|h
       . exact h
       . exact yj h T
      exact⟨by rw[(H.2.2.1 (o.trans i)).1 w hf,(I.2.2.1 i).1 w hf],d⟩
  . have D:(⟨3,htv_lt⟩: Fin 4)≠⟨0,by omega⟩:=by intro h;injection h with h';omega
    have h0:(⟨3,htv_lt⟩: Fin 4)≠⟨1,by omega⟩:=by intro h;injection h with h';omega
    have hm:(⟨3,htv_lt⟩: Fin 4)≠⟨2,by omega⟩:=by intro h;injection h with h';omega
    simp only[i,D,h0,hm,↓reduceIte] at d;by_cases U:w∈A
    . simp only[U,↓reduceIte] at d;exact⟨by rw[(H.2.2.2 (o.trans i)).2 w U,(I.2.2.2 i).2 w U],d⟩
    . simp only[U,↓reduceIte] at d;have hg:w∈B∪C:=by
       rcases qc hw with h|h
       . rcases qc h with hA|hB
         . exact yj hA U
         . exact yb hB
       . exact yc h
      exact⟨d,by rw[(H.2.2.2 (o.trans i)).1 w hg,(I.2.2.2 i).1 w hg]⟩
 funext x y
 by_cases V:x∈Z
 . by_cases r:y∈Z
   . have hb:=yl K (⟨x,V⟩,y);dsimp only[p] at hb;simp only[r,↓reduceIte] at hb;exact hb
   . have t:y∈A∪B∪C:=by
      rw[N,qx] at r;push Not at r;exact r
     exact (S x V y t).1
 . have h6:x∈A∪B∪C:=by
    rw[N,qx] at V;push Not at V;exact V
   by_cases r:y∈Z
   . exact (S y r x h6).2
   . have t:y∈A∪B∪C:=by
      rw[N,qx] at r;push Not at r;exact r
     rcases qc h6 with hx|L
     . rcases qc hx with ha|Y
       . rcases qc t with E|M
         . rcases qc E with v|F
           . by_cases j:x=y
             . subst j;rw[h7.1.1 x,h8.1.1 x]
             . have W:g x y=false:=y6.mpr λh=>j (k.2.2.2.1 x ha y v h);have X:f x y=false:=y6.mpr λh=>j (m.2.2.2.1 x ha y v h);rw[W,X]
           . have q:(x,y)∈g1 g A B<->(x,y)∈g1 f A B:=by rw[hq,ht]
             simp only[g1,wa,wb,ha,F,z5] at q;exact z6.mpr q
         . have q:(x,y)∈g3 g A C<->(x,y)∈g3 f A C:=by rw[hs,hv]
           simp only[g3,wa,wb,ha,M,z5] at q;cases h1:g x y<;>cases h2:f x y<;>simp_all
       . rcases qc t with E|M
         . rcases qc E with v|F
           . rw[k.2.2.2.2.2.2.1 x Y y v,m.2.2.2.2.2.2.1 x Y y v]
           . by_cases j:x=y
             . subst j;rw[h7.1.1 x,h8.1.1 x]
             . have W:g x y=false:=y6.mpr λh=>j (k.2.2.2.2.1 x Y y F h);have X:f x y=false:=y6.mpr λh=>j (m.2.2.2.2.1 x Y y F h);rw[W,X]
         . have q:(x,y)∈g2 g B C<->(x,y)∈g2 f B C:=by rw[hr,hu]
           simp only[g2,wa,wb,Y,M,z5] at q;exact z6.mpr q
     . rcases qc t with E|M
       . rcases qc E with v|F
         . rw[k.2.2.2.2.2.2.2.2 x L y v,m.2.2.2.2.2.2.2.2 x L y v]
         . rw[k.2.2.2.2.2.2.2.1 x L y F,m.2.2.2.2.2.2.2.1 x L y F]
       . by_cases j:x=y
         . subst j;rw[h7.1.1 x,h8.1.1 x]
         . have W:g x y=false:=y6.mpr λh=>j (k.2.2.2.2.2.1 x L y M h);have X:f x y=false:=y6.mpr λh=>j (m.2.2.2.2.2.1 x L y M h);rw[W,X]
calc #hh<=#(yo:Finset (({z:Fin n // z∈Z}->Fin 4)× ({z:Fin n // z∈Z} × Fin n->Bool))):=qy φ (λ_ _=>ya) hj
 _=4^#Z*2^(#Z*n):=by simp[Fintype.card_coe]}
lemma g6 {n:ℕ} (A B C:l n): #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ((O (A×ˢC)).erase ∅)).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1)=
 ∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^#B:=by{
classical
let f:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1
let e:=f.filter λt=>t.2.2=∅;let d:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ((O (A×ˢC)).erase ∅)).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1
have x:#f=#e+#d:=by
 have y:Disjoint e d:=by rw[qv];intro t u v;have j:=(J u).2;have F:=(w4.mp (q6 (q6 (J v).1).2).2).1;exact F j
 have o:e∪d=f:=by ext ⟨G,H,M⟩;simp only[e,d,f,wf,wa,wb,w4];by_cases I:M=∅<;>tauto
 rw[←o,qs y]
have w:#e=2^(#B*(#A+#C)):=by
 let K (t:q0 n × q0 n × q0 n):=(t.1,t.2.1);have p:#e=#((O (A×ˢB))×ˢ(O (B×ˢC))):=by
  refine card_bij (λt _=>K t) ?_ ?_ ?_
  . intro t m;have L:=(J (J m).1).1;exact q7 ⟨(q6 L).1,(q6 (q6 L).2).1⟩
  . intro⟨G1,H1,M1⟩ u ⟨G2,H2,M2⟩ v i;have j:=(J u).2;have a:=(J v).2;dsimp only[K] at i;simp only[yx] at i;dsimp only at j a;rw[i.1,i.2,j,a]
  . intro⟨G,H⟩ k;obtain⟨D,E⟩:=q6 k;refine⟨(G,H,∅),Q ⟨Q ⟨q7
     ⟨D,q7 ⟨E,q9 (w1 _)⟩⟩,
     w1 _⟩,rfl⟩,rfl⟩
 rw[p,qn,qo,qo,qn,qn,←yf]
 congr 1;ring
have b:#f=∑M∈(O (A×ˢC)),(vk A C M)^#B:=by
 rw[vr,j0,←qz (g:=λt=>(t.1,t.2.1))
  (t:=(O (A×ˢB))×ˢ(O (B×ˢC)))
  (λt m=>q7 ⟨(q6 (J m).1).1,(q6 (q6 (J m).1).2).1⟩),
  sum_product]
 apply wj rfl;intro G D;apply wj rfl;intro H E;rw[qp,y7,mul_one,←qo];refine card_bij (λt _=>t.2.2) ?_ ?_ ?_
 . intro⟨G',H',M⟩ m;obtain⟨N,k⟩:=J m;simp only[yx] at k;obtain⟨rfl,rfl⟩:=k;exact q9 (J N).2
 . intro⟨G1,H1,M1⟩ u ⟨G2,H2,M2⟩ v i;have q:=(J u).2;have r:=(J v).2;simp only[yx] at q r;dsimp only at i;rw[q.1,q.2,r.1,r.2,i]
 . intro M I;have c:=q8 I;refine⟨(G,H,M),Q ⟨Q ⟨q7
    ⟨D,q7 ⟨E,q9 (c.trans (y9))⟩⟩,
    c⟩,rfl⟩,rfl⟩
have z:∑M∈(O (A×ˢC)),(vk A C M)^#B =(vk A C ∅)^#B+∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^#B:=(add_sum_erase _ _ (q9 (w1 _))).symm;have P:(vk A C ∅)^#B=2^(#B*(#A+#C)):=by
 have R:vj A C ∅=O A×ˢ(O C):=by ext ⟨S,T⟩;simp[vj]
 rw[vk,R,qn,qo,qo,←yf,←yg,z3 (#A+#C) #B]
dsimp only[d] at x;omega}
inductive _zS144|mk
open Classical in
lemma g7 : ∀ᶠ n:ℕ in atTop,#((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C:l n,vf P A B C ∅/\#A<=435*n/1000/\#C<=435*n/1000)*2^(n/100)<=
 q5 n:=by{
classical
filter_upwards [ob,jc (10^7)] with n hmac hn7
have hs:10^6<=n:=ym (by norm_num) hn7;let f:=(yo:Finset (Layering n)).filter λL =>
 let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2;
 #A<=435*n/1000/\#C<=435*n/1000/\
 49*n/100<=#B/\#B<=51*n/100
let d (L:Layering n):=(q1 n).filter λP =>
 let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2
 q4 P/\¬ot P/\vf P A B C ∅
have Y:((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C:l n,vf P A B C ∅/\#A<=435*n/1000/\#C<=435*n/1000)⊆f.biUnion d:=by
 intro P K;obtain⟨_,b,i,A,B,C,m,o,q⟩:=J K;have ⟨hcore,hZeq,_,H,X,_⟩:=m;have ⟨hAB,hBC,hAC,_⟩:=hcore;have R:∀x:Fin n,x∈A\/x∈B\/x∈C:=by
  intro x;by_contra ho;have hx:x∈(A∪B∪C)ᶜ:=qx.mpr λh=>by
   simp only[wf] at h;tauto
  rw[←hZeq] at hx;exact w0 x hx
 let L:Layering n:=λx =>
  if x∈A then ⟨0,by omega⟩ else if x∈B then ⟨1,by omega⟩ else ⟨2,by omega⟩
 have E:(yo.filter λx:Fin n=>(L x).val=0)=A:=by
  ext x;dsimp only[L];simp only[wa,qw,z5];split_ifs with ha hb
  . exact⟨λ_=>ha,λ_=>rfl⟩
  . exact⟨λh=>yj h (by decide),λh=>yj h ha⟩
  . exact⟨λh=>yj h (by decide),λh=>yj h ha⟩
 have F:(yo.filter λx:Fin n=>(L x).val=1)=B:=by
  ext x;dsimp only[L];simp only[wa,qw,z5];split_ifs with ha hb
  . exact⟨by simp,λh=>yj h (qv.mp hAB ha)⟩
  . simp[hb]
  . exact⟨by simp,λh=>yj h hb⟩
 have G:(yo.filter λx:Fin n=>(L x).val=2)=C:=by
  ext x;dsimp only[L];simp only[wa,qw,z5];split_ifs with ha hb
  . exact⟨by simp,λh=>yj h (qv.mp hAC ha)⟩
  . exact⟨by simp,λh=>yj h (qv.mp hBC hb)⟩
  . rcases R x with h|h|h
    . exact yj h ha
    . exact yj h hb
    . simp[h]
 refine qh ⟨L,Q ⟨qw L,?_⟩,Q ⟨qw P,?_⟩⟩
 . dsimp only;rw[E,F,G];exact⟨o,q,H,X⟩
 . dsimp only;rw[E,F,G];exact⟨b,i,m⟩
have k:∀L∈f,#(d L)*2^(n/100)<=#(O (optionalPairs L)):=by
 intro L hL;obtain⟨_,o,q,H,X⟩:=J hL;let A:=yo.filter λx:Fin n=>(L x).val=0;let B:=yo.filter λx:Fin n=>(L x).val=1;let C:=yo.filter λx:Fin n=>(L x).val=2;let j:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ((O (A×ˢC)).erase ∅)).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1
 let T (P:Rel n):=(g1 P A B,g2 P B C,g3 P A C);have y:∀P∈d L,T P∈j:=by
  intro P K;obtain⟨_,b,i,m⟩:=J K;have Z:g3 P A C≠∅:=by
   intro h4;apply i;refine ov b m λa ha c hc=>?_
   by_contra hg;have h0:P a c=false:=y6.mpr hg;have g:(a,c)∈g3 P A C:=Q ⟨q7 ⟨ha,hc⟩,h0⟩;rw[h4] at g;exact w0 _ g
  refine Q ⟨q7 ⟨q9 (y9),q7 ⟨q9 (y9),w4.mpr ⟨Z,q9 (y9)⟩⟩⟩,g4 b A B C⟩
 have h3:Set.InjOn T ↑(d L):=by
  intro e h5 N h6 z;obtain⟨_,h7,_,V⟩:=J h5;obtain⟨_,h8,_,W⟩:=J h6;simp only[T,yx] at z;obtain⟨h9,hd,he⟩:=z;have r:=g5 A B C ∅ (g1 e A B) (g2 e B C) (g3 e A C);simp only[card_empty,pow_zero,zero_mul,mul_one] at r;let S:=(q1 n).filter λP =>
   q4 P/\vf P A B C ∅/\
   g1 P A B=g1 e A B/\g2 P B C=g2 e B C/\g3 P A C=g3 e A C
  have hh:e∈S:=Q ⟨ya,h7,V,rfl,rfl,rfl⟩;have hi:N∈S:=Q ⟨ya,h8,W,h9.symm,hd.symm,he.symm⟩;exact card_le_one.mp r e hh N hi
 have hBl':49*n/100<=#B:=H;have p:#(d L)<=2^(#B*(#A+#C)- n/100):=by
  calc #(d L)<=#j:=qy T y h3
   _=∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^#B:=g6 A B C
   _<=2^(#B*(#A+#C)- n/100):=hmac A C #B o q (by omega) ((zt B))
 have w:#(optionalPairs L)=#B*(#A+#C):=by
  have z:optionalPairs L=(A×ˢB)∪(B×ˢC):=by ext ⟨u,v⟩;simp only[optionalPairs,wa,qw,z5,wf,wb,A,B,C];have hu:=(L u).isLt;have hv:=(L v).isLt;omega
  have U:Disjoint (A×ˢB) (B×ˢC):=by rw[qv];intro⟨u,v⟩ h1 h2;have h1':=(J (q6 h1).1).2;have h2':=(J (q6 h2).1).2;omega
  rw[z,qs U,qn,qn];ring
 rw[qo,w];by_cases hq:#A+#C=0
 . have hk:A=∅:=jy.mp (by omega);have hl:C=∅:=jy.mp (by omega);have hm:d L=∅:=by
    rw[zf];intro P K;have g:=y P K;have hn:=(w4.mp (q6 (q6 (J g).1).2).2).1;have I:=q8 (w4.mp (q6 (q6 (J g).1).2).2).2;rw[hk,hl,empty_product,subset_empty] at I;exact hn I
   rw[hm,card_empty,zero_mul];exact zo _
 . have D:n/100<=#B*(#A+#C):=by
    have h1:#B*1<=#B*(#A+#C):=wy #B (by omega);omega
   calc #(d L)*2^(n/100)<=2^(#B*(#A+#C)- n/100)*2^(n/100):=yd p
    _=2^(#B*(#A+#C)- n/100+n/100):=by rw[←yf]
    _=2^(#B*(#A+#C)):=by rw[ja D]
calc _<=(∑L∈f,#(d L))*2^(n/100):=yd ((qk Y).trans qq)
 _=∑L∈f,#(d L)*2^(n/100):=wi _ _ _
 _<=∑L∈f,#(O (optionalPairs L)):=qm k
 _<=∑L:Layering n,#(O (optionalPairs L)):=j4 (w2 _) (λ_ _ _=>zo _)
 _=q5 n:=d5 n}
def g8 {n:ℕ} (A B:l n) (G:q0 n) (s:ℕ):Prop:=∃S T:l n,S⊆A/\T⊆B/\#S=s/\#T=s/\((∀a∈S,∀b∈T,(a,b)∉G)\/(∀a∈S,∀b∈T,(a,b)∈G))
def g9 {n:ℕ} (A B C:l n) (G_AB G_BC:q0 n) (s:ℕ):Prop:=g8 A B G_AB s\/g8 B C G_BC s
lemma ga {n:ℕ} (A B C T:l n) (R:T⊆B) (Allow:Finset (l n × l n)) (K:ℕ) (hK:#Allow<=K): #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\
 ∀y∈T,(A.filter (λa=>(a,y)∈t.1),C.filter (λc=>(y,c)∈t.2.1))∈Allow)<=
 K^#T*∑M∈(O (A×ˢC)),(vk A C M)^(#B-#T):=by{
classical
let S:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\
 ∀y∈T,(A.filter (λa=>(a,y)∈t.1),C.filter (λc=>(y,c)∈t.2.1))∈Allow
rw[j0,←qz (g:=λt=>t.2.2)
 (t:=(O (A×ˢC)))
 (λt N=>(q6 (q6 (J N).1).2).2),
 yr]
apply qm;intro M hM;rw[qp,y7,mul_one];let v:=S.filter λt=>t.2.2=M;let B':=B\T;let f:=(wu λ_ : {y:Fin n // y∈T}=>Allow)×ˢ
 (wu λ_ : {y:Fin n // y∈B'}=>vj A C M)
let w (t:q0 n × q0 n × q0 n):
 ({y:Fin n // y∈T}->l n × l n)×
 ({y:Fin n // y∈B'}->l n × l n):=
 (λy=>(A.filter (λa=>(a,y.1)∈t.1),C.filter (λc=>(y.1,c)∈t.2.1)),λy=>(A.filter (λa=>(a,y.1)∈t.1),C.filter (λc=>(y.1,c)∈t.2.1)))
have x:∀t∈v,w t∈f:=by
 intro⟨G,H,M'⟩ N;obtain⟨z,rfl⟩:=J N;obtain⟨_,u,P⟩:=J z;refine q7 ⟨wv.mpr λ⟨y,i⟩=>P y i,wv.mpr λ⟨y,i⟩=>?_⟩;have U:y∈B:=(qa i).1;refine Q ⟨q7
  ⟨q9 (y9),q9 (y9)⟩,?_⟩
 intro a o c q Z;exact (J (u Z)).2 y U
  ⟨(J o).2,(J q).2⟩
have E:Set.InjOn w ↑v:=by
 intro⟨G1,H1,M1⟩ h1 ⟨G2,H2,M2⟩ h2 b;obtain⟨p,rfl⟩:=J h1;obtain⟨D,rfl⟩:=J h2;have V:G1⊆A×ˢB:=q8 (q6 (J p).1).1;have W:H1⊆B×ˢC:=q8 (q6 (q6 (J p).1).2).1;have X:G2⊆A×ˢB:=q8 (q6 (J D).1).1;have Y:H2⊆B×ˢC:=q8 (q6 (q6 (J D).1).2).1;simp only[w,yx] at b;obtain⟨r,m⟩:=b;have F:G1=G2:=by
  ext ⟨a,y⟩;constructor<;>intro j
  . obtain⟨o,i⟩:=q6 (V j);by_cases d:y∈T
    . have e:=yk Prod.fst (yl r ⟨y,d⟩);exact (J ((yw.mp e a).mp (Q ⟨o,j⟩))).2
    . have hyB':y∈B':=qb ⟨i,d⟩;have e:=yk Prod.fst (yl m ⟨y,hyB'⟩);exact (J ((yw.mp e a).mp (Q ⟨o,j⟩))).2
  . obtain⟨o,i⟩:=q6 (X j);by_cases d:y∈T
    . have e:=yk Prod.fst (yl r ⟨y,d⟩);exact (J ((yw.mp e a).mpr (Q ⟨o,j⟩))).2
    . have hyB':y∈B':=qb ⟨i,d⟩;have e:=yk Prod.fst (yl m ⟨y,hyB'⟩);exact (J ((yw.mp e a).mpr (Q ⟨o,j⟩))).2
 have I:H1=H2:=by
  ext ⟨y,c⟩;constructor<;>intro k
  . obtain⟨i,q⟩:=q6 (W k);by_cases d:y∈T
    . have e:=yk Prod.snd (yl r ⟨y,d⟩);exact (J ((yw.mp e c).mp (Q ⟨q,k⟩))).2
    . have hyB':y∈B':=qb ⟨i,d⟩;have e:=yk Prod.snd (yl m ⟨y,hyB'⟩);exact (J ((yw.mp e c).mp (Q ⟨q,k⟩))).2
  . obtain⟨i,q⟩:=q6 (Y k);by_cases d:y∈T
    . have e:=yk Prod.snd (yl r ⟨y,d⟩);exact (J ((yw.mp e c).mpr (Q ⟨q,k⟩))).2
    . have hyB':y∈B':=qb ⟨i,d⟩;have e:=yk Prod.snd (yl m ⟨y,hyB'⟩);exact (J ((yw.mp e c).mpr (Q ⟨q,k⟩))).2
 rw[F,I]
have L:#B'=#B-#T:=qu R
calc #v<=#f:=qy w x E
 _=#Allow^#T*(vk A C M)^(#B-#T):=by dsimp only[f];rw[qn,ww,ww,prod_const,prod_const,wq,wq,zl,zl,L,vk]
 _<=K^#T*(vk A C M)^(#B-#T):=yd (y1 hK #T)}
open Classical in
lemma gb {n:ℕ} (_hn6:10^6<=n) (U:∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100)) {A B C:l n} (ha:Disjoint A B) (I:#A<=435*n/1000) (K:#C<=435*n/1000) (hn:49*n/100<=#B):
 let s:=4*n/1000;
 #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\g8 A B t.1 s)<=
  4*2^n*2^(#B*(#A+#C)- s^2):=by{
classical
intro s;have hk:#B<=n:=(zt B);have k:s<=#B:=by dsimp only[s];omega
have E:48*n/100<=#B-s:=by dsimp only[s];omega
have hsum_b':∑M∈(O (A×ˢC)),(vk A C M)^(#B-s)<=2*2^((#B-s)*(#A+#C)):=by
 rw[←add_sum_erase _ _ (q9 (w1 _))];have h0:(vk A C ∅)^(#B-s)=2^((#B-s)*(#A+#C)):=by
  have he:vj A C ∅=O A×ˢ(O C):=by ext ⟨S,T⟩;simp[vj]
  rw[vk,he,qn,qo,qo,←yf,←yg,z3 (#A+#C)]
 have V:=U A C (#B-s) I K E (by omega);have W:2^((#B-s)*(#A+#C)- n/100)<=2^((#B-s)*(#A+#C)):=y8 (yz _ _);linarith only[h0,V,W]
have q:∀(S T:l n) (flag:Bool),S⊆A->T⊆B->#S=s->#T=s->#(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\
 if flag then ∀a∈S,∀y∈T,(a,y)∉t.1 else ∀a∈S,∀y∈T,(a,y)∈t.1)<=
 2*2^(#B*(#A+#C)- s^2):=by
 intro S T flag i z r p;let e:=(O A×ˢO C).filter λst =>
  if flag then Disjoint S st.1 else S⊆st.1
 have j:#e<=2^(#A+#C-s):=by
  let L (st:l n × l n):=(st.1\S,st.2);have N:∀st∈e,L st∈(O (A\S))×ˢ(O C):=by
   intro⟨X,Y⟩ hc;obtain⟨v,_⟩:=J hc;exact q7
    ⟨q9 (ji (q8 (q6 v).1) (j8 _)),(q6 v).2⟩
  have Z:Set.InjOn L ↑e:=by
   intro⟨X1,Y1⟩ V ⟨X2,Y2⟩ W R;simp only[L,yx] at R;obtain⟨hd,rfl⟩:=R;have w:=(J V).2;have x:=(J W).2
   congr 1;ext a
   by_cases g:a∈S
   . cases flag
     . simp only[j9,↓reduceIte] at w x;exact⟨λ_=>x g,λ_=>w g⟩
     . simp only[↓reduceIte] at w x;exact⟨λh=>yj h (qv.mp w g),λh=>yj h (qv.mp x g)⟩
   . have:=yw.mp hd a
     simp only[wd,g,kr,and_true] at this;exact this
  have h3:#S<=#A:=qk i
  calc #e<=#((O (A\S))×ˢO C):=qy L N Z
   _=2^(#A-s+#C):=by rw[qn,qo,qo,qu i,r,←yf]
   _=2^(#A+#C-s):=by congr 1;omega
 have h4:(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\
  if flag then ∀a∈S,∀y∈T,(a,y)∉t.1 else ∀a∈S,∀y∈T,(a,y)∈t.1)⊆
  (((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
   t.2.2⊆vq A B C t.1 t.2.1/\
   ∀y∈T,(A.filter (λa=>(a,y)∈t.1),C.filter (λc=>(y,c)∈t.2.1))∈e):=by
  intro⟨G,H,M⟩ ht;obtain⟨v,f,o⟩:=J ht;refine Q ⟨v,f,λy hy=>Q ⟨q7
   ⟨q9 (y9),q9 (y9)⟩,?_⟩⟩
  cases flag
  . simp only[j9,↓reduceIte] at o ⊢;intro a g;exact Q ⟨i g,o a g y hy⟩
  . simp only[↓reduceIte] at o ⊢;rw[qv];intro a g h8;exact o a g y hy (J h8).2
 have h3:s<=#A:=r ▸ qk i;have u:s*(#A+#C-s)+(#B-s)*(#A+#C)=#B*(#A+#C)- s^2:=by
  have F:s<=#A+#C:=by omega
  have hb:s^2<=#B*(#A+#C):=by rw[sq];exact wz k F
  zify [F,k,hb];ring
 calc _<=(2^(#A+#C-s))^#T *∑M∈(O (A×ˢC)),(vk A C M)^(#B-#T):=(qk h4).trans (ga A B C T z e _ j)
  _<=2^(s*(#A+#C-s))*(2*2^((#B-s)*(#A+#C))):=by rw[p,←yg,z3 (#A+#C-s) s];exact ye hsum_b'
  _=2*2^(s*(#A+#C-s)+(#B-s)*(#A+#C)):=by rw[yf];ring
  _=2*2^(#B*(#A+#C)- s^2):=by rw[u]
let d:=A.powersetCard s×ˢB.powersetCard s×ˢ(yo:Finset Bool);have D:#d<=2*2^n:=by
 have h5:#A+#B<=n:=by rw[←qs ha];exact (zt _)
 have P:∀X:l n,#(X.powersetCard s)<=2^#X:=λX=>by
  rw[←qo];exact qk λY hY=>q9 (w8.mp hY).1
 calc #d=#(A.powersetCard s)*(#(B.powersetCard s)*2):=by simp[d,card_product]
  _<=2^#A*(2^#B*2):=by have:=P A;have:=P B;gcongr
  _=2*2^(#A+#B):=by rw[yf];ring
  _<=2*2^n:=wy 2 (y8 h5)
let m (idx:l n × l n × Bool):=
 ((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\
  if idx.2.2 then ∀a∈idx.1,∀y∈idx.2.1,(a,y)∉t.1 else ∀a∈idx.1,∀y∈idx.2.1,(a,y)∈t.1
have h6:(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\g8 A B t.1 s)⊆d.biUnion m:=by
 intro t ht;obtain⟨v,f,S,T,i,z,r,p,hf|hg⟩:=J ht
 . exact qh ⟨(S,T,true),
    q7 ⟨w8.mpr ⟨i,r⟩,q7 ⟨w8.mpr ⟨z,p⟩,ya⟩⟩,
    Q ⟨v,f,by simpa using hf⟩⟩
 . exact qh ⟨(S,T,false),
    q7 ⟨w8.mpr ⟨i,r⟩,q7 ⟨w8.mpr ⟨z,p⟩,ya⟩⟩,
    Q ⟨v,f,by simpa using hg⟩⟩
calc _<=#(d.biUnion m):=qk h6
 _<=∑idx∈d,#(m idx):=qq
 _<=∑_idx∈d,2*2^(#B*(#A+#C)- s^2):=by
  apply qm;intro⟨S,T,flag⟩ h9;obtain⟨hS,hi⟩:=q6 h9;obtain⟨hT,_⟩:=q6 hi;exact q S T flag (w8.mp hS).1 (w8.mp hT).1
   (w8.mp hS).2 (w8.mp hT).2
 _=#d*(2*2^(#B*(#A+#C)- s^2)):=by rw[qp,y7]
 _<=(2*2^n)*(2*2^(#B*(#A+#C)- s^2)):=yd D
 _=4*2^n*2^(#B*(#A+#C)- s^2):=by ring}
open Classical in
lemma gc {n:ℕ} (p:10^6<=n) (o:∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100)) {A B C:l n} (W:Disjoint A B) (Z:Disjoint B C) (j:#A<=435*n/1000) (k:#C<=435*n/1000) (D:49*n/100<=#B):
 let s:=4*n/1000;
 #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\g9 A B C t.1 t.2.1 s)<=
  8*2^n*2^(#B*(#A+#C)- s^2):=by{
classical
intro s;have q:=gb p o W j k D;have r:#(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\g8 B C t.2.1 s)<=
 4*2^n*2^(#B*(#A+#C)- s^2):=by
 let g (t:q0 n × q0 n × q0 n):=
  (t.2.1.image Prod.swap,t.1.image Prod.swap,t.2.2.image Prod.swap)
 have e:∀(E:q0 n) (x y:Fin n),(x,y)∈E.image Prod.swap<->(y,x)∈E:=λE x y=>by
  simp only[wh,Prod.exists,Prod.swap,yx];exact⟨λ⟨a,b,h,q,r⟩=>q ▸ r ▸ h,λh=>⟨y,x,h,rfl,rfl⟩⟩
 have f:∀(X Y:l n) (E:q0 n),E⊆X×ˢY->E.image Prod.swap⊆Y×ˢX:=λX Y E hE ⟨y,x⟩ hyx=>by
  have ⟨hx,hy⟩:=q6 (hE ((e E y x).mp hyx));exact q7 ⟨hy,hx⟩
 have z:∀t∈((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter (λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\g8 B C t.2.1 s),
  g t∈((O (C×ˢB))×ˢ(O (B×ˢA))×ˢ(O (C×ˢA))).filter λt =>
   t.2.2⊆vq C B A t.1 t.2.1/\g8 C B t.1 s:=by
  intro⟨G,H,M⟩ V;obtain⟨i,d,T,S,F,I,K,L,h0|h3⟩:=J V
  . have N:=q8 (q6 i).1;have P:=q8 (q6 (q6 i).2).1;have u:=q8 (q6 (q6 i).2).2;refine Q ⟨q7 ⟨q9 (f _ _ _ P),q7 ⟨q9 (f _ _ _ N),q9 (f _ _ _ u)⟩⟩,λ⟨c,a⟩ hca=>Q
     ⟨f _ _ _ u hca,λy hy ⟨hcy,hya⟩=>(J (d ((e M c a).mp hca))).2 y hy
      ⟨(e G y a).mp hya,(e H c y).mp hcy⟩⟩,
     S,T,I,F,L,K,yh λc hc y hy h=>h0 y hy c hc ((e H c y).mp h)⟩
  . have N:=q8 (q6 i).1;have P:=q8 (q6 (q6 i).2).1;have u:=q8 (q6 (q6 i).2).2;refine Q ⟨q7 ⟨q9 (f _ _ _ P),q7 ⟨q9 (f _ _ _ N),q9 (f _ _ _ u)⟩⟩,λ⟨c,a⟩ hca=>Q
     ⟨f _ _ _ u hca,λy hy ⟨hcy,hya⟩=>(J (d ((e M c a).mp hca))).2 y hy
      ⟨(e G y a).mp hya,(e H c y).mp hcy⟩⟩,
     S,T,I,F,L,K,yi λc hc y hy=>(e H c y).mpr (h3 y hy c hc)⟩
 have R:Set.InjOn g ↑(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\g8 B C t.2.1 s):=by
  intro⟨G1,H1,M1⟩ _ ⟨G2,H2,M2⟩ _ m;simp only[g,yx] at m;have v:∀(E1 E2:q0 n),E1.image Prod.swap=E2.image Prod.swap->E1=E2:=λE1 E2 h=>by
   ext ⟨x,y⟩;rw[←e E1 y x,←e E2 y x,h]
  rw[v G1 G2 m.2.1,v H1 H2 m.1,v M1 M2 m.2.2]
 have w:=gb p o Z.symm k j D;rw[add_comm #C #A] at w;exact (qy g z R).trans w
have U:(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\g9 A B C t.1 t.2.1 s)⊆
 (((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\g8 A B t.1 s)∪
 (((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\g8 B C t.2.1 s):=by
 intro t V;obtain⟨i,d,q|r⟩:=J V
 . exact yb (Q ⟨i,d,q⟩)
 . exact yc (Q ⟨i,d,r⟩)
have hu:=(qk U).trans (qr _ _);linarith only[hu,q,r]}
lemma gd (n b:ℕ) (d:b<=n): n.choose b*2^(n-b)*2^(b*(n-b))<=q5 n:=by
 dsimp only[q5];exact single_le_sum (f:=λk=>n.choose k*2^(n-k)*2^(k*(n-k)))
  (λ_ _=>zo _) (w7.mpr (z1 d))
lemma gf {n:ℕ} (S:Finset (l n)): ∑B∈S,2^(n-#B)*2^(#B*(n-#B))<=(n+1)*q5 n:=by{
classical
calc ∑B∈S,2^(n-#B)*2^(#B*(n-#B))=∑b∈yp (n+1),∑B∈S.filter (λB=>#B=b),2^(n-#B)*2^(#B*(n-#B)):=by rw[←qz (g:=Finset.card) (t:=yp (n+1))];intro B _;exact w7.mpr (z1 ((zt B)))
 _<=∑_b∈yp (n+1),q5 n:=by
  apply qm;intro b f;have e:b<=n:=z2.mp (w7.mp f);have d:S.filter (λB=>#B=b)⊆(q2 n).powersetCard b:=λB hB=>w8.mpr ⟨w2 _,(J hB).2⟩
  calc ∑B∈S.filter (λB=>#B=b),2^(n-#B)*2^(#B*(n-#B))=#(S.filter (λB=>#B=b))*(2^(n-b)*2^(b*(n-b))):=by
        rw[wj rfl λB hB=>by rw[(J hB).2],qp,y7]
   _<=n.choose b*(2^(n-b)*2^(b*(n-b))):=yd
    ((qk d).trans (by rw[wp,wq,wt]))
   _=n.choose b*2^(n-b)*2^(b*(n-b)):=by ring
   _<=q5 n:=gd n b e
 _=(n+1)*q5 n:=by rw[qp,wr,y7]}
lemma gg {n:ℕ} (U:l n) (M:q0 n) (f:ry (λ_ _=>True) U M):2*#M<=#U:=by{
have j:Disjoint (M.image Prod.fst) (M.image Prod.snd):=by
 rw[qv];intro x u v;obtain⟨p,d,rfl⟩:=qi u;obtain⟨q,i,e⟩:=qi v;by_cases k:p=q
 . subst k;exact (f.1 p d).2.2.1 e.symm
 . exact (f.2 p d q i k).2.1 e.symm
have o:#(M.image Prod.fst)=#M:=w9 λp d q i e=>by
 by_contra g;exact (f.2 p d q i g).1 e
have r:#(M.image Prod.snd)=#M:=w9 λp d q i e=>by
 by_contra g;exact (f.2 p d q i g).2.2.2 e
have m:M.image Prod.fst∪M.image Prod.snd⊆U:=wo
 (λx hx=>by obtain⟨p,d,rfl⟩:=qi hx;exact (f.1 p d).1)
 (λx hx=>by obtain⟨p,d,rfl⟩:=qi hx;exact (f.1 p d).2.1)
have t:=qk m;rw[qs j,o,r] at t;omega}
open Classical in
lemma gh {n:ℕ} (U:l n) (m:ℕ): #(((O (U×ˢU)).filter λM=>ry (λ_ _=>True) U M).filter λM=>#M=m)<=(n^2)^m:=by{
have e:(((O (U×ˢU)).filter λM=>ry (λ_ _=>True) U M).filter λM=>#M=m)⊆(U×ˢU).powersetCard m:=λM hM =>
 w8.mpr ⟨q8 (J (J hM).1).1,(J hM).2⟩
have f:#(U×ˢU)<=n^2:=(zu _);have d:(#(U×ˢU)).choose m*m.factorial=(#(U×ˢU)).descFactorial m:=(Nat.mul_comm _ _).trans (zq _ _).symm
calc _<=#((U×ˢU).powersetCard m):=qk e
 _=(#(U×ˢU)).choose m:=wp m _
 _<=(#(U×ˢU)).choose m*m.factorial:=zn _ (jq m)
 _=(#(U×ˢU)).descFactorial m:=d
 _<=#(U×ˢU)^m:=jb _ _
 _<=(n^2)^m:=y1 f m}
open Classical in
lemma gi : ∀ᶠ n:ℕ in atTop,
 let s:=4*n/1000;
 #((q1 n).filter λP =>
  q4 P/\
  ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\g9 A B C (g1 P A B) (g2 P B C) s)*2^(n/100)<=
  q5 n:=by{
classical
filter_upwards [ob,jc (10^7)] with n hmac hn7
have h9:10^6<=n:=ym (by norm_num) hn7;intro s;let f:=(yo:Finset (l n)).filter λB =>
 49*n/100<=#B/\#B<=51*n/100
let d (B:l n):=
 ((Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000).biUnion λZ =>
  ((O (Bᶜ \ Z)).filter λA=>#A<=435*n/1000/\#((Bᶜ \ Z)\A)<=435*n/1000).image
   λA=>(A,(Bᶜ \ Z)\A,Z))
let e (B:l n) (t:l n × l n × l n):=
 (q1 n).filter λP =>
  q4 P/\vf P t.1 B t.2.1 t.2.2/\
  g9 t.1 B t.2.1 (g1 P t.1 B) (g2 P B t.2.1) s
have hd:((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\g9 A B C (g1 P A B) (g2 P B C) s)⊆
 f.biUnion λB=>(d B).biUnion (e B):=by
 intro P N;obtain⟨_,m,A,B,C,Z,j,h0,h4,hp,v⟩:=J N;have ⟨hcore,hZeq,hZk,S,hc,_⟩:=j;have ⟨D,E,hAC,_⟩:=hcore;have U:Z⊆Bᶜ:=by intro z hz;rw[hZeq,qx] at hz;exact qx.mpr λhzB=>hz (yb (yc hzB))
 have V:A⊆Bᶜ \ Z:=by intro a ha;refine qb ⟨qx.mpr (qv.mp D ha),?_⟩;rw[hZeq,qx];intro h;exact h (yb (yb ha))
 have c:(Bᶜ \ Z)\A=C:=by
  ext x;simp only[wd,qx,hZeq,wf,ku,not_and,not_not];constructor
  . rintro⟨⟨hxB,hABC⟩,hxA⟩
    exact hABC ⟨hxA,hxB⟩
  . intro R;exact⟨⟨zp.mp E R,λ_=>R⟩,zp.mp hAC R⟩
 refine qh ⟨B,Q ⟨ya,S,hc⟩,qh ⟨(A,C,Z),?_,Q ⟨ya,m,j,v⟩⟩⟩;refine qh ⟨Z,Q ⟨q9 U,hp,hZk⟩,qj ⟨A,Q ⟨q9 V,h0,c ▸ h4⟩,by rw[c]⟩⟩
have q:∀B∈f,#((d B).biUnion (e B))*((n+1)*2^(n/100))<=2^(n-#B)*2^(#B*(n-#B)):=by
 intro B hB;obtain⟨_,S,hc⟩:=J hB;have l3:#B<=n:=(zt B);have i:#(d B)<=2^(19*n/100000+19)*2^(n-#B):=by
  have p:#(Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000)<=2^(19*n/100000+19):=by have r:(Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000)⊆(Bᶜ.powerset.filter λZ=>#Z<=n/100000):=λZ hZ=>Q ⟨(J hZ).1,(J hZ).2.2⟩;have hk:#Bᶜ<=n:=(zt _);exact (qk r).trans ((oo Bᶜ hk).trans (ol n))
  calc #(d B)<=∑Z∈Bᶜ.powerset.filter (λZ=>1<=#Z/\#Z<=n/100000),#(((O (Bᶜ \ Z)).filter λA=>#A<=435*n/1000/\#((Bᶜ \ Z)\A)<=435*n/1000).image
        λA=>(A,(Bᶜ \ Z)\A,Z)):=qq
   _<=∑_Z∈Bᶜ.powerset.filter (λZ=>1<=#Z/\#Z<=n/100000),2^(n-#B):=by
    apply qm;intro Z _
    calc _<=#((O (Bᶜ \ Z)).filter λA=>#A<=435*n/1000/\#((Bᶜ \ Z)\A)<=435*n/1000):=j7
     _<=#(O (Bᶜ \ Z)):=qk (y9)
     _=2^#(Bᶜ \ Z):=qo _
     _<=2^(n-#B):=by
      apply y8;have h1:#(Bᶜ \ Z)<=#Bᶜ:=qk w3;have h2:#Bᶜ=n-#B:=by rw[jl,wt]
      omega
   _=#(Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000)*2^(n-#B):=by rw[qp,y7]
   _<=2^(19*n/100000+19)*2^(n-#B):=yd p
 have w:∀t∈d B,#(e B t)<=8*2^n*2^(#B*(n-#B)- s^2)*(4^(n/100000)*2^((n/100000)*n)):=by
  intro t ht;obtain⟨Z,hZ,hj⟩:=qg ht;obtain⟨hr,_,T⟩:=J hZ;obtain⟨A,hA,rfl⟩:=qi hj;obtain⟨o,h7,h8⟩:=J hA;have D:Disjoint A B:=by rw[qv];intro a ha hs;exact (qx.mp (qa (q8 o ha)).1) hs
  have E:Disjoint B ((Bᶜ \ Z)\A):=by rw[qv];intro y hu hv;exact (qx.mp (qa (qa hv).1).1) hu
  let g:=((O (A×ˢB))×ˢ(O (B×ˢ((Bᶜ \ Z)\A)))×ˢ(O (A×ˢ((Bᶜ \ Z)\A)))).filter λtr =>
   tr.2.2⊆vq A B ((Bᶜ \ Z)\A) tr.1 tr.2.1/\g9 A B ((Bᶜ \ Z)\A) tr.1 tr.2.1 s
  have W:∀P∈e B (A,(Bᶜ \ Z)\A,Z),(g1 P A B,g2 P B ((Bᶜ \ Z)\A),g3 P A ((Bᶜ \ Z)\A))∈g:=by intro P N;obtain⟨_,m,_,v⟩:=J N;exact Q ⟨q7 ⟨q9 (y9),q7 ⟨q9 (y9),q9 (y9)⟩⟩,g4 m A B _,v⟩
  have u:#(e B (A,(Bᶜ \ Z)\A,Z))<=#g*(4^#Z*2^(#Z*n)):=by
   rw[j0,←qz W]
   calc _<=∑_tr∈g,4^#Z*2^(#Z*n):=by
         apply qm;intro⟨G,H,M⟩ _;rw[qp,y7,mul_one];have r:(e B (A,(Bᶜ \ Z)\A,Z)).filter
          (λP=>(g1 P A B,g2 P B ((Bᶜ \ Z)\A),g3 P A ((Bᶜ \ Z)\A))=(G,H,M))⊆
          (q1 n).filter (λP =>
           q4 P/\vf P A B ((Bᶜ \ Z)\A) Z/\
           g1 P A B=G/\g2 P B ((Bᶜ \ Z)\A)=H/\g3 P A ((Bᶜ \ Z)\A)=M):=by
          intro P N;obtain⟨hw,k⟩:=J N;obtain⟨_,m,j,_⟩:=J hw;simp only[yx] at k;exact Q ⟨ya,m,j,k.1,k.2.1,k.2.2⟩
         exact (qk r).trans (g5 A B _ Z G H M)
    _=#g*(4^#Z*2^(#Z*n)):=by rw[qp,y7]
  have X:=gc h9 hmac D E h7 h8 S;have F:#A+#((Bᶜ \ Z)\A)<=n-#B:=by
   have h1:#A+#((Bᶜ \ Z)\A)=#(Bᶜ \ Z):=by
    have:=j5 (q8 o);omega
   have h2:#(Bᶜ \ Z)<=#Bᶜ:=qk w3;have h3:#Bᶜ=n-#B:=by rw[jl,wt]
   omega
  have hx:2^(#B*(#A+#((Bᶜ \ Z)\A))- s^2)<=2^(#B*(n-#B)- s^2):=y8 (Nat.sub_le_sub_right (ye F) _);have Y:4^#Z*2^(#Z*n)<=4^(n/100000)*2^((n/100000)*n):=wz (y8 T)
   (y8 (wx n T))
  calc #(e B (A,(Bᶜ \ Z)\A,Z))<=#g*(4^#Z*2^(#Z*n)):=u
   _<=(8*2^n*2^(#B*(#A+#((Bᶜ \ Z)\A))- s^2))*(4^(n/100000)*2^((n/100000)*n)):=wz X Y
   _<=(8*2^n*2^(#B*(n-#B)- s^2))*(4^(n/100000)*2^((n/100000)*n)):=by gcongr
 have he:19*n/100000+19+3+n+2*(n/100000)+(n/100000)*n+n+n/100<=s^2:=by
  have I:39*n<=s*10000:=by dsimp only[s];omega
  have hf:(39*n)^2<=(s*10000)^2:=y1 I 2;have hb:(n/100000)*100000<=n:=y2 n 100000;have hm:(n/100000)*n*100000<=n*n:=by
   calc (n/100000)*n*100000=((n/100000)*100000)*n:=by ring
    _<=n*n:=wx n hb
  have hn:(19*n/100000)*100000<=19*n:=y2 _ _;have hg:(n/100)*100<=n:=y2 _ _;nlinarith only[hf,hb,hm,hn,hg,h9]
 have K:s^2<=#B*(n-#B):=by
  have I:s<=#B:=by dsimp only[s];omega
  have ho:s<=n-#B:=by dsimp only[s];omega
  rw[sq];exact wz I ho
 have L:n+1<=2^n:=by have h1:=Nat.lt_two_pow_self (n:=n);omega
 have hh:4^(n/100000)=2^(2*(n/100000)):=by rw[yg];norm_num
 calc #((d B).biUnion (e B))*((n+1)*2^(n/100))<=(∑t∈d B,#(e B t))*((n+1)*2^(n/100)):=yd qq
  _<=(#(d B)*(8*2^n*2^(#B*(n-#B)- s^2)*(4^(n/100000)*2^((n/100000)*n))))*(2^n*2^(n/100)):=by
   have b:∑t∈d B,#(e B t)<=#(d B)*(8*2^n*2^(#B*(n-#B)- s^2)*(4^(n/100000)*2^((n/100000)*n))):=by
    calc _<=∑_t∈d B,8*2^n*2^(#B*(n-#B)- s^2)*(4^(n/100000)*2^((n/100000)*n)):=qm w
     _=_:=by rw[qp,y7]
   exact wz b (yd L)
  _<=(2^(19*n/100000+19)*2^(n-#B))*(2^3*2^n*2^(#B*(n-#B)- s^2)*(2^(2*(n/100000))*2^((n/100000)*n)))*(2^n*2^(n/100)):=by
   rw[hh,show (8:ℕ)=2^3 by norm_num]
   exact yd (yd i)
  _=2^(n-#B)*(2^(19*n/100000+19+3+n+2*(n/100000)+(n/100000)*n+n+n/100)*2^(#B*(n-#B)- s^2)):=by simp only[yf];ring
  _<=2^(n-#B)*(2^(s^2)*2^(#B*(n-#B)- s^2)):=ye (yd (y8 he))
  _=2^(n-#B)*2^(#B*(n-#B)):=by rw[←yf,Nat.add_sub_of_le K]
have hi:#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\g9 A B C (g1 P A B) (g2 P B C) s)*((n+1)*2^(n/100))<=
 (n+1)*q5 n:=by
 calc _<=(∑B∈f,#((d B).biUnion (e B)))*((n+1)*2^(n/100)):=yd ((qk hd).trans qq)
  _=∑B∈f,#((d B).biUnion (e B))*((n+1)*2^(n/100)):=wi _ _ _
  _<=∑B∈f,2^(n-#B)*2^(#B*(n-#B)):=qm q
  _<=(n+1)*q5 n:=gf f
exact ka (by linarith only[hi]) (Nat.succ_pos n)}
def gj {n:ℕ} (A B:l n) (G_AB:q0 n):l n:=A.filter λa=>vt G_AB B a<=#B/4\/#B-#B/4<=vt G_AB B a
def gk {n:ℕ} (B C:l n) (G_BC:q0 n):l n:=C.filter λc=>vu G_BC B c<=#B/4\/#B-#B/4<=vu G_BC B c
def gl {n:ℕ} (A B C:l n) (G_AB G_BC:q0 n):l n:=B.filter λy =>
 let d:=vu G_AB A y+(#C-vt G_BC C y)
 d<=(#A+#C)/ 4\/(#A+#C)- (#A+#C)/ 4<=d
open Classical in
lemma gm {n:ℕ} (ad:10^6<=n) (ld:∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100)) {A B C d:l n} (h7:d⊆A) (a7:#A<=435*n/1000) (hx:#C<=435*n/1000) (ae:49*n/100<=#B):
 let s:=4*n/1000;
 #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\¬g9 A B C t.1 t.2.1 s/\
  d⊆gj A B t.1)*2^(#d*(12*n/1000))<=
  2*2^(#B*(#A+#C)):=by{
classical
intro s;let A':=A\d;have lr:A'⊆A:=w3;have lf:#A'=#A-#d:=qu h7;have lg:#d<=#A:=qk h7;have l6:#B<=n:=(zt B);let v:=((O (A'×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A'×ˢC))).filter λt =>
 t.2.2⊆vq A' B C t.1 t.2.1/\¬g8 B C t.2.1 s
have Y:#v<=2*2^(#B*(#A'+#C)):=by
 let j:=((O (A'×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A'×ˢC))).filter λt =>
  t.2.2⊆vq A' B C t.1 t.2.1
 have hd:v⊆j:=λt ht=>Q ⟨(J ht).1,(J ht).2.1⟩;have D:#j=∑M∈(O (A'×ˢC)),(vk A' C M)^#B:=by
  have ls:=g6 A' B C;rw[←add_sum_erase _ _ (q9 (w1 _)),←ls];let E0:=j.filter λt=>t.2.2=∅;let E1:=((O (A'×ˢB))×ˢ(O (B×ˢC))×ˢ((O (A'×ˢC)).erase ∅)).filter λt =>
   t.2.2⊆vq A' B C t.1 t.2.1
  have hz:Disjoint E0 E1:=by
   rw[qv];intro t P E;exact (w4.mp (q6 (q6 (J E).1).2).2).1
    (J P).2
  have ho:E0∪E1=j:=by ext ⟨G,H,M⟩;simp only[E0,E1,j,wf,wa,wb,w4];by_cases hM:M=∅<;>tauto
  have lt:#E0=(vk A' C ∅)^#B:=by
   have h0:vj A' C ∅=O A'×ˢ(O C):=by ext ⟨S,T⟩;simp[vj]
   rw[vk,h0,qn,qo,qo,←yf,←yg,z3 (#A'+#C)];have li:#E0=#((O (A'×ˢB))×ˢ(O (B×ˢC))):=by
    refine card_bij (λt _=>(t.1,t.2.1)) ?_ ?_ ?_
    . intro t ht;have L:=(J (J ht).1).1;exact q7 ⟨(q6 L).1,(q6 (q6 L).2).1⟩
    . intro⟨G1,H1,M1⟩ P ⟨G2,H2,M2⟩ E x;have e1:=(J P).2;have e2:=(J E).2;simp only[yx] at x;dsimp only at e1 e2;rw[x.1,x.2,e1,e2]
    . intro⟨G,H⟩ a0;obtain⟨hG,hH⟩:=q6 a0;exact⟨(G,H,∅),Q ⟨Q ⟨q7
       ⟨hG,q7 ⟨hH,q9 (w1 _)⟩⟩,
       w1 _⟩,rfl⟩,rfl⟩
   rw[li,qn,qo,qo,qn,qn,←yf];congr 1;ring
  rw[←ho,qs hz,lt]
 have h0:(vk A' C ∅)^#B=2^(#B*(#A'+#C)):=by
  have he:vj A' C ∅=O A'×ˢ(O C):=by ext ⟨S,T⟩;simp[vj]
  rw[vk,he,qn,qo,qo,←yf,←yg,z3 (#A'+#C)]
 have P:=ld A' C #B (by omega) hx (by omega) l6;have E:2^(#B*(#A'+#C)- n/100)<=2^(#B*(#A'+#C)):=y8 (yz _ _);have h3:#j<=2*2^(#B*(#A'+#C)):=by rw[D,←add_sum_erase _ _ (q9 (w1 _))];linarith only[h0,P,E]
 exact (qk hd).trans h3
have hp:∀R:q0 n,¬g8 B C R s->#((O B×ˢO C).filter λnm =>
 (#(nm.1)<=#B/4\/#B-#B/4<=#(nm.1))/\
 ∀c∈nm.2,∀y∈nm.1,(y,c)∉R)*2^(12*n/1000)<=2^#B:=by
 intro R h5;let r:=(O B×ˢO C).filter λnm =>
  (#(nm.1)<=#B/4\/#B-#B/4<=#(nm.1))/\
  ∀c∈nm.2,∀y∈nm.1,(y,c)∉R
 let f:=r.filter λnm=>#(nm.1) < s;let e:=r.filter λnm=>s<=#(nm.1);have hl:r⊆f∪e:=by
  intro nm p;by_cases h8:#(nm.1) < s
  . exact yb (Q ⟨p,h8⟩)
  . exact yc (Q ⟨p,le_of_not_gt h8⟩)
 have l0:#f<=2^(10*n/250+10)*2^#C:=by
  have hd:f⊆((O B).filter λN=>#N<=n/250)×ˢ(O C):=by
   intro⟨N,M⟩ p;obtain⟨D,h8⟩:=J p;obtain⟨L,_⟩:=J D;exact q7 ⟨Q ⟨(q6 L).1,by dsimp only[s] at h8;dsimp only at h8 ⊢;omega⟩,(q6 L).2⟩
  calc #f<=#(((O B).filter λN=>#N<=n/250)×ˢO C):=qk hd
   _=#((O B).filter λN=>#N<=n/250)*2^#C:=by rw[qn,qo]
   _<=2^(10*n/250+10)*2^#C:=yd ((oo B l6).trans (oj n))
 have lj:#e*2^(3*#B/16)<=2*2^(#B+s):=by
  let i:=(O B).filter λN=>#N<=#B/4\/#B-#B/4<=#N;have hq:#i*2^(3*#B/16)<=2*2^#B:=by
   have hr:#i=∑k∈(yp (#B+1)).filter
    (λk=>k<=#B/4\/#B-#B/4<=k),(#B).choose k:=by
    rw[j0,←qz (g:=Finset.card)
     (t:=(yp (#B+1)).filter (λk=>k<=#B/4\/#B-#B/4<=k))]
    . apply wj rfl;intro k hk;rw[qp,y7,mul_one,←wp k B]
      congr 1;ext N
      simp only[i,wa,wc,w8];have lu:=(J hk).2;exact⟨λ⟨⟨hN,_⟩,z⟩=>⟨hN,z⟩,λ⟨hN,z⟩=>⟨⟨hN,z ▸ lu⟩,z⟩⟩
    . intro N hN;obtain⟨a1,a2⟩:=J hN;exact Q ⟨w7.mpr
       (z1 (qk (q8 a1))),a2⟩
   rw[hr];exact od #B
  have l1:∀nm∈e,nm.1∈i:=λnm p=>by
   obtain⟨D,_⟩:=J p;obtain⟨L,lp,_⟩:=J D;exact Q ⟨(q6 L).1,lp⟩
  have hm:#e<=#i*2^s:=by
   rw[j0,←qz l1]
   calc _<=∑_N∈i,2^s:=by
         apply qm;intro N hN;rw[qp,y7,mul_one];by_cases l7:s<=#N
         . let U:=C.filter λc=>∀y∈N,(y,c)∉R;have l2:#U < s:=by
            by_contra l8;push Not at l8;obtain⟨T,l9,a3⟩:=wl l7;obtain⟨S,la,a4⟩:=wl l8;exact h5 ⟨T,S,l9.trans (q8 (J hN).1),la.trans (y9),a3,a4,yh λy K c z=>(J (la z)).2 y (l9 K)⟩
           have hs:∀nm∈e.filter (λnm=>nm.1=N),nm.2∈(O U):=by intro⟨N',M'⟩ p;obtain⟨hM,rfl⟩:=J p;obtain⟨D,_⟩:=J hM;obtain⟨L,_,l4⟩:=J D;rw[wc];intro c z;exact Q ⟨q8 (q6 L).2 z,l4 c z⟩
           calc #(e.filter λnm=>nm.1=N)<=#(O U):=by
                 refine qy Prod.snd hs ?_
                 intro⟨N1,M1⟩ P ⟨N2,M2⟩ E x;have e1:=(J P).2;have e2:=(J E).2;dsimp only at e1 e2 x;rw[e1,e2,x]
            _=2^#U:=qo U
            _<=2^s:=y8 l2.le
         . have lv:e.filter (λnm=>nm.1=N)=∅:=by
            rw[zf];intro nm p;obtain⟨hM,hr⟩:=J p;exact l7 (hr ▸ (J hM).2)
           rw[lv,card_empty];exact zo _
    _=#i*2^s:=by rw[qp,y7]
  calc #e*2^(3*#B/16)<=(#i*2^s)*2^(3*#B/16):=yd hm
   _=(#i*2^(3*#B/16))*2^s:=by ring
   _<=(2*2^#B)*2^s:=yd hq
   _=2*2^(#B+s):=by rw[yf];ring
 have hu:#f*2^(12*n/1000)*2<=2^#B:=by
  have hg:(10*n/250+10)+#C+(12*n/1000)+1<=#B:=by omega
  calc #f*2^(12*n/1000)*2<=(2^(10*n/250+10)*2^#C)*2^(12*n/1000)*2^1:=by rw[pow_one];exact wx 2 (yd l0)
   _=2^((10*n/250+10)+#C+(12*n/1000)+1):=by simp only[yf]
   _<=2^#B:=y8 hg
 have l3:#e*2^(12*n/1000)*2<=2^#B:=by
  have hg:s+(12*n/1000)+2<=3*#B/16:=by dsimp only[s];omega
  have lk:(#e*2^(12*n/1000)*2)*2^(3*#B/16)<=2^#B*2^(3*#B/16):=by
   calc (#e*2^(12*n/1000)*2)*2^(3*#B/16)=(#e*2^(3*#B/16))*(2*2^(12*n/1000)):=by ring
    _<=(2*2^(#B+s))*(2*2^(12*n/1000)):=yd lj
    _=2^#B*2^(s+(12*n/1000)+2):=by rw[yf,yf,yf];ring
    _<=2^#B*2^(3*#B/16):=ye (y8 hg)
  exact zy lk (by positivity)
 have aa:#r<=#f+#e:=(qk hl).trans (qr _ _);have E:#r*2^(12*n/1000)*2<=2^#B+2^#B:=by
  calc #r*2^(12*n/1000)*2<=(#f+#e)*2^(12*n/1000)*2:=by gcongr
   _=#f*2^(12*n/1000)*2+#e*2^(12*n/1000)*2:=by ring
   _<=2^#B+2^#B:=z0 hu l3
 dsimp only[r] at E;omega
let u:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\¬g9 A B C t.1 t.2.1 s/\d⊆gj A B t.1
let q (t:q0 n × q0 n × q0 n):=
 (t.1∩(A'×ˢB),t.2.1,t.2.2∩(A'×ˢC))
have Z:∀t∈u,q t∈v:=by
 intro⟨G,H,M⟩ ht;obtain⟨L,F,hv,_⟩:=J ht;refine Q ⟨q7 ⟨q9 z9,q7 ⟨(q6 (q6 L).2).1,q9 z9⟩⟩,?_,λh=>hv (yi h)⟩;intro⟨a,c⟩ I;obtain⟨hM,lq⟩:=ws.mp I;refine Q ⟨lq,λy K ⟨P,E⟩=>
  (J (F hM)).2 y K ⟨(ws.mp P).1,E⟩⟩
have h4:∀b0∈v,#(u.filter λt=>q t=b0)*2^(#d*(12*n/1000))<=2^(#d*#B):=by
 intro⟨G',H,M'⟩ a5;have h5:¬g8 B C H s:=(J a5).2.2;let m:=(O B×ˢO C).filter λnm =>
  (#(nm.1)<=#B/4\/#B-#B/4<=#(nm.1))/\
  ∀c∈nm.2,∀y∈nm.1,(y,c)∉H
 let φ (t:q0 n × q0 n × q0 n)
  (a : {a:Fin n // a∈d}):l n × l n:=
  (B.filter λy=>(a.1,y)∈t.1,C.filter λc=>(a.1,c)∈t.2.2)
 have hmaps_φ : ∀t∈u.filter (λt=>q t=(G',H,M')),φ t∈wu (λ_ : {a:Fin n // a∈d}=>m):=by
  intro⟨G,H0,M⟩ ht;obtain⟨l5,hw⟩:=J ht;simp only[q,yx] at hw;obtain⟨_,rfl,_⟩:=hw;obtain⟨_,F,_,a6⟩:=J l5;rw[wv];intro⟨a,ha⟩;refine Q ⟨q7
   ⟨q9 (y9),q9 (y9)⟩,
   (J (a6 ha)).2,λc z y K hH=>?_⟩
  exact (J (F (J z).2)).2 y (J K).1
   ⟨(J K).2,hH⟩
 have hinj_φ : Set.InjOn φ ↑(u.filter λt=>q t=(G',H,M')):=by
  intro⟨G1,H1,M1⟩ P ⟨G2,H2,M2⟩ E x;obtain⟨lb,V⟩:=J P;obtain⟨lc,W⟩:=J E;simp only[q,yx] at V W;have lw:G1⊆A×ˢB:=q8 (q6 (J lb).1).1;have lx:M1⊆A×ˢC:=q8 (q6 (q6 (J lb).1).2).2;have ly:G2⊆A×ˢB:=q8 (q6 (J lc).1).1;have lz:M2⊆A×ˢC:=q8 (q6 (q6 (J lc).1).2).2;have lm:G1=G2:=by
   ext ⟨a,y⟩;constructor<;>intro X
   . obtain⟨ha,K⟩:=q6 (lw X);by_cases w:a∈d
     . have hf:=yk Prod.fst (yl x ⟨a,w⟩);exact (J ((yw.mp hf y).mp (Q ⟨K,X⟩))).2
     . have o:(a,y)∈G1∩(A'×ˢB):=
        ws.mpr ⟨X,q7 ⟨qb ⟨ha,w⟩,K⟩⟩
       rw[V.1,←W.1] at o;exact (ws.mp o).1
   . obtain⟨ha,K⟩:=q6 (ly X);by_cases w:a∈d
     . have hf:=yk Prod.fst (yl x ⟨a,w⟩);exact (J ((yw.mp hf y).mpr (Q ⟨K,X⟩))).2
     . have o:(a,y)∈G2∩(A'×ˢB):=
        ws.mpr ⟨X,q7 ⟨qb ⟨ha,w⟩,K⟩⟩
       rw[W.1,←V.1] at o;exact (ws.mp o).1
  have ln:M1=M2:=by
   ext ⟨a,c⟩;constructor<;>intro I
   . obtain⟨ha,z⟩:=q6 (lx I);by_cases w:a∈d
     . have hf:=yk Prod.snd (yl x ⟨a,w⟩);exact (J ((yw.mp hf c).mp (Q ⟨z,I⟩))).2
     . have o:(a,c)∈M1∩(A'×ˢC):=
        ws.mpr ⟨I,q7 ⟨qb ⟨ha,w⟩,z⟩⟩
       rw[V.2.2,←W.2.2] at o;exact (ws.mp o).1
   . obtain⟨ha,z⟩:=q6 (lz I);by_cases w:a∈d
     . have hf:=yk Prod.snd (yl x ⟨a,w⟩);exact (J ((yw.mp hf c).mpr (Q ⟨z,I⟩))).2
     . have o:(a,c)∈M2∩(A'×ˢC):=
        ws.mpr ⟨I,q7 ⟨qb ⟨ha,w⟩,z⟩⟩
       rw[W.2.2,←V.2.2] at o;exact (ws.mp o).1
  rw[lm,V.2.1,W.2.1,ln]
 have h9:#(u.filter λt=>q t=(G',H,M'))<=#m^#d:=by
  calc _<=#(wu λ_ : {a:Fin n // a∈d}=>m):=qy φ hmaps_φ hinj_φ
   _=#m^#d:=by rw[ww,prod_const,wq,zl]
 calc #(u.filter λt=>q t=(G',H,M'))*2^(#d*(12*n/1000))<=#m^#d*(2^(12*n/1000))^#d:=by rw[←yg,z3 (12*n/1000)];exact yd h9
  _=(#m*2^(12*n/1000))^#d:=by rw[←mul_pow]
  _<=(2^#B)^#d:=y1 (hp H h5) #d
  _=2^(#d*#B):=by rw[←yg,z3 #B]
have hn:#B*(#A'+#C)+#d*#B=#B*(#A+#C):=by zify [lf,lg];ring
calc #u*2^(#d*(12*n/1000))=(∑b0∈v,#(u.filter λt=>q t=b0))*2^(#d*(12*n/1000)):=by
      rw[j0,←qz Z]
      congr 1;apply wj rfl;intro b0 _;rw[qp,y7,mul_one]
 _=∑b0∈v,#(u.filter λt=>q t=b0)*2^(#d*(12*n/1000)):=wi _ _ _
 _<=∑_b0∈v,2^(#d*#B):=qm h4
 _=#v*2^(#d*#B):=by rw[qp,y7]
 _<=(2*2^(#B*(#A'+#C)))*2^(#d*#B):=yd Y
 _=2*2^(#B*(#A'+#C)+#d*#B):=by rw[yf];ring
 _=2*2^(#B*(#A+#C)):=by rw[hn]}
open Classical in
lemma gn {n:ℕ} (L:10^6<=n) (F:∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100)) {A B C f:l n} (o:f⊆C) (v:#A<=435*n/1000) (w:#C<=435*n/1000) (N:49*n/100<=#B):
 let s:=4*n/1000;
 #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\¬g9 A B C t.1 t.2.1 s/\
  f⊆gk B C t.2.1)*2^(#f*(12*n/1000))<=
  2*2^(#B*(#A+#C)):=by{
classical
intro s;let i (t:q0 n × q0 n × q0 n):=
 (t.2.1.image Prod.swap,t.1.image Prod.swap,t.2.2.image Prod.swap)
have d:∀(E:q0 n) (x y:Fin n),(x,y)∈E.image Prod.swap<->(y,x)∈E:=by intro E x y;simp only[wh,Prod.exists,Prod.swap,yx];exact⟨λ⟨a,b,h,h1,h2⟩=>h1 ▸ h2 ▸ h,λh=>⟨y,x,h,rfl,rfl⟩⟩
have e:∀(X Y:l n) (E:q0 n),E⊆X×ˢY->E.image Prod.swap⊆Y×ˢX:=by intro X Y E hE ⟨y,x⟩ W;have P:=(d E y x).mp W;have ⟨hx,hy⟩:=q6 (hE P);exact q7 ⟨hy,hx⟩
let p:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\¬g9 A B C t.1 t.2.1 s/\f⊆gk B C t.2.1
let R:=((O (C×ˢB))×ˢ(O (B×ˢA))×ˢ(O (C×ˢA))).filter λt =>
 t.2.2⊆vq C B A t.1 t.2.1/\¬g9 C B A t.1 t.2.1 s/\f⊆gj C B t.1
have z:∀t∈p,i t∈R:=by
 intro⟨G,H,M⟩ ht;obtain⟨K,m,g,Z⟩:=J ht;have hG:G⊆A×ˢB:=q8 (q6 K).1;have hH:H⊆B×ˢC:=q8 (q6 (q6 K).2).1;have U:M⊆A×ˢC:=q8 (q6 (q6 K).2).2;refine Q ⟨q7 ⟨q9 (e _ _ _ hH),q7 ⟨q9 (e _ _ _ hG),q9 (e _ _ _ U)⟩⟩,?_,?_,?_⟩
 . intro⟨c,a⟩ D;have V:=(d M c a).mp D;refine Q ⟨e _ _ _ U D,λy hy ⟨hcy,hya⟩=>
    (J (m V)).2 y hy ⟨(d G y a).mp hya,(d H c y).mp hcy⟩⟩
 . rintro (⟨S,T,hSC,hTB,hSc,hTc,hcl|hfl⟩|⟨T,S,hTB,hSA,hTc,hSc,hcl|hfl⟩)
   . exact g (yi ⟨T,S,hTB,hSC,hTc,hSc,yh λy hy c q h=>hcl c q y hy ((d H c y).mpr h)⟩)
   . exact g (yi ⟨T,S,hTB,hSC,hTc,hSc,yi λy hy c q=>(d H c y).mp (hfl c q y hy)⟩)
   . exact g (yh ⟨S,T,hSA,hTB,hSc,hTc,yh λa ha y hy h=>hcl y hy a ha ((d G y a).mpr h)⟩)
   . exact g (yh ⟨S,T,hSA,hTB,hSc,hTc,yi λa ha y hy=>(d G y a).mp (hfl y hy a ha)⟩)
 . intro c q;have k:vt (H.image Prod.swap) B c=vu H B c:=by
    dsimp only[vt,vu];congr 1;ext y;simp only[wa,d]
   have hc':=J (Z q);exact Q ⟨hc'.1,by rw[k];exact hc'.2⟩
have I:Set.InjOn i ↑p:=by
 intro⟨G1,H1,M1⟩ _ ⟨G2,H2,M2⟩ _ j;simp only[i,yx] at j;have r:∀(E1 E2:q0 n),E1.image Prod.swap=E2.image Prod.swap->E1=E2:=by intro E1 E2 h;ext ⟨x,y⟩;rw[←d E1 y x,←d E2 y x,h]
 rw[r G1 G2 j.2.1,r H1 H2 j.1,r M1 M2 j.2.2]
have u:=gm L F o w v N;rw[add_comm #C #A] at u;exact (yd (qy i z I)).trans u}
open Classical in
lemma gp {n:ℕ} (hw:10^6<=n) (h8:∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100)) {A B C B_sub:l n} (f:Disjoint A C) (o:B_sub⊆B) (Y:#B_sub<=10*n/1000) (I:#A<=435*n/1000) (K:#C<=435*n/1000) (hz:49*n/100<=#B) (hj:489*n/1000<=#A+#C): #(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\B_sub⊆gl A B C t.1 t.2.1)*
 2^(#B_sub*(80*n/1000))<=
 2*2^(#B*(#A+#C)):=by{
classical
have l0:#B<=n:=(zt B);have i:#B_sub<=#B:=qk o;let m:=#A+#C;let e:=(O A×ˢO C).filter λst =>
 let d:=#(st.1)+(#C-#(st.2))
 d<=m/4\/m-m/4<=d
have j:#e*2^(80*n/1000)<=2^m:=by
 let q:=(O (A∪C)).filter λU=>#U<=m/4\/m-m/4<=#U;have p:#(A∪C)=m:=qs f;let D (st:l n × l n):l n:=st.1∪(C\st.2);have L:∀st∈e,D st∈q:=by
  intro⟨S,T⟩ ho;obtain⟨W,hg⟩:=J ho;have Z:S⊆A:=q8 (q6 W).1;have hl:T⊆C:=q8 (q6 W).2;have N:Disjoint S (C\T):=f.mono Z w3;have P:#(S∪(C\T))=#S+(#C-#T):=by rw[qs N,qu hl]
  exact Q ⟨q9
   (wo (Z.trans wm) (w3.trans wn)),
   by rw[P];exact hg⟩
 have h9:Set.InjOn D ↑e:=by
  intro⟨S1,T1⟩ R ⟨S2,T2⟩ V h7;have h3:S1⊆A:=q8 (q6 (J R).1).1;have h4:T1⊆C:=q8 (q6 (J R).1).2;have h5:S2⊆A:=q8 (q6 (J V).1).1;have h6:T2⊆C:=q8 (q6 (J V).1).2;have ha:S1=S2:=by ext x;have r:=yw.mp h7 x;simp only[D,wf,wd] at r;exact⟨λh=>(r.mp (yh h)).elim id (λhc=>yj hc.1 (qv.mp f (h3 h))),λh=>(r.mpr (yh h)).elim id (λhc=>yj hc.1 (qv.mp f (h5 h)))⟩
  have hb:T1=T2:=by
   ext x;have r:=yw.mp h7 x;simp only[D,wf,wd] at r;constructor<;>intro h
   . by_contra E;rcases r.mpr (yi ⟨h4 h,E⟩) with hA|hC
     . exact qv.mp f (h3 hA) (h4 h)
     . exact hC.2 h
   . by_contra E;rcases r.mp (yi ⟨h6 h,E⟩) with hA|hC
     . exact qv.mp f (h5 hA) (h6 h)
     . exact hC.2 h
  rw[ha,hb]
 have u:#q=∑k∈(yp (m+1)).filter (λk=>k<=m/4\/m-m/4<=k),m.choose k:=by
  rw[j0,←qz (g:=Finset.card)
   (t:=(yp (m+1)).filter (λk=>k<=m/4\/m-m/4<=k))]
  . apply wj rfl;intro k hk;rw[qp,y7,mul_one,←p,←wp k (A∪C)]
    congr 1;ext U
    simp only[q,wa,wc,w8];have hm:=(J hk).2;exact⟨λ⟨⟨F,_⟩,hc⟩=>⟨F,hc⟩,λ⟨F,hc⟩=>⟨⟨F,hc ▸ hm⟩,hc⟩⟩
  . intro U F;obtain⟨X,hp⟩:=J F;exact Q ⟨w7.mpr
     (z1 ((qk (q8 X)).trans p.le)),hp⟩
 have hn:#e*2^(3*m/16)<=2*2^m:=(yd (qy D L h9)).trans
  (by rw[u];exact od m)
 have hd:80*n/1000+1<=3*m/16:=by dsimp only[m];omega
 have hf:#e*2^(80*n/1000)*2<=2*2^m:=by
  calc #e*2^(80*n/1000)*2=#e*2^(80*n/1000+1):=by rw[pow_succ];ring
   _<=#e*2^(3*m/16):=ye (y8 hd)
   _<=2*2^m:=hn
 linarith only[hf]
have v:(((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
 t.2.2⊆vq A B C t.1 t.2.1/\B_sub⊆gl A B C t.1 t.2.1)⊆
 (((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λt =>
  t.2.2⊆vq A B C t.1 t.2.1/\
  ∀y∈B_sub,(A.filter (λa=>(a,y)∈t.1),C.filter (λc=>(y,c)∈t.2.1))∈e):=by
 intro⟨G,H,M⟩ ht;obtain⟨W,z,hq⟩:=J ht;refine Q ⟨W,z,λy hy=>Q ⟨q7
  ⟨q9 (y9),q9 (y9)⟩,
  (J (hq hy)).2⟩⟩
have hsum_b':∑M∈(O (A×ˢC)),(vk A C M)^(#B-#B_sub)<=2*2^((#B-#B_sub)*m):=by
 rw[←add_sum_erase _ _ (q9 (w1 _))];have h0:(vk A C ∅)^(#B-#B_sub)=2^((#B-#B_sub)*m):=by
  have he:vj A C ∅=O A×ˢ(O C):=by ext ⟨S,T⟩;simp[vj]
  rw[vk,he,qn,qo,qo,←yf,←yg,z3 m]
 have R:=h8 A C (#B-#B_sub) I K (by omega) (by omega);have V:2^((#B-#B_sub)*m-n/100)<=2^((#B-#B_sub)*m):=y8 (yz _ _);linarith only[h0,R,V]
have w:#B_sub*m+(#B-#B_sub)*m=#B*m:=by rw[←add_mul,Nat.add_sub_of_le i]
calc _<=(#e^#B_sub*∑M∈(O (A×ˢC)),(vk A C M)^(#B-#B_sub))*2^(#B_sub*(80*n/1000)):=yd ((qk v).trans
      (ga A B C B_sub o e #e le_rfl))
 _=(#e*2^(80*n/1000))^#B_sub *∑M∈(O (A×ˢC)),(vk A C M)^(#B-#B_sub):=by rw[mul_pow,←yg,z3 (80*n/1000)];ring
 _<=(2^m)^#B_sub*(2*2^((#B-#B_sub)*m)):=wz (y1 j #B_sub) hsum_b'
 _=2*2^(#B_sub*m+(#B-#B_sub)*m):=by rw[←yg,z3 m #B_sub,yf];ring
 _=2*2^(#B*m):=by rw[w]}
open Classical in
lemma gq : ∀ᶠ n:ℕ in atTop,
 let s:=4*n/1000;
 #((q1 n).filter λP =>
  q4 P/\
  ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\3*n/1000<=#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)))*2^(n/100)<=
  q5 n:=by{
classical
filter_upwards [ob,jc (10^7)] with n hmac hn7
have T:10^6<=n:=ym (by norm_num) hn7;intro s;let q:=n/1000;let k:=(yo:Finset (l n)).filter λB =>
 49*n/100<=#B/\#B<=51*n/100
let d (B:l n):=
 ((Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000).biUnion λZ =>
  ((O (Bᶜ \ Z)).filter λA=>#A<=435*n/1000/\#((Bᶜ \ Z)\A)<=435*n/1000).image
   λA=>(A,(Bᶜ \ Z)\A,Z))
let e (B:l n) (t:l n × l n × l n):=
 (q1 n).filter λP =>
  q4 P/\vf P t.1 B t.2.1 t.2.2/\
  ¬g9 t.1 B t.2.1 (g1 P t.1 B) (g2 P B t.2.1) s/\
  3*n/1000<=#(gj t.1 B (g1 P t.1 B))+#(gl t.1 B t.2.1 (g1 P t.1 B) (g2 P B t.2.1))+#(gk B t.2.1 (g2 P B t.2.1))
have hv:((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\3*n/1000<=#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)))⊆
 k.biUnion λB=>(d B).biUnion (e B):=by
 intro P b;obtain⟨_,I,A,B,C,Z,c,hp,hq,lf,i,r⟩:=J b;have ⟨hcore,hZeq,hZk,K,hu,_⟩:=c;have ⟨hAB,hBC,h0,_⟩:=hcore;have hi:Z⊆Bᶜ:=λz hz=>by
  rw[hZeq,qx] at hz;exact qx.mpr λhzB=>hz (yb (yc hzB))
 have hj:A⊆Bᶜ \ Z:=λa ha =>
  qb ⟨qx.mpr (qv.mp hAB ha),by
   rw[hZeq,qx];intro h;exact h (yb (yb ha))⟩
 have W:(Bᶜ \ Z)\A=C:=by ext x;simp only[wd,qx,hZeq,wf,ku,not_and,not_not];exact⟨λ⟨⟨hxB,hABC⟩,hxA⟩=>hABC ⟨hxA,hxB⟩,λhxC=>⟨⟨zp.mp hBC hxC,λ_=>hxC⟩,zp.mp h0 hxC⟩⟩
 refine qh ⟨B,Q ⟨ya,K,hu⟩,qh ⟨(A,C,Z),?_,Q ⟨ya,I,c,i,r⟩⟩⟩;refine qh ⟨Z,Q ⟨q9 hi,lf,hZk⟩,qj ⟨A,Q ⟨q9 hj,hp,W ▸ hq⟩,by rw[W]⟩⟩
have L:∀B∈k,#((d B).biUnion (e B))*((n+1)*2^(n/100))<=2^(n-#B)*2^(#B*(n-#B)):=by
 intro B hB;obtain⟨_,K,hu⟩:=J hB;have l4:#B<=n:=(zt B);have hh:#(d B)<=2^(19*n/100000+19)*2^(n-#B):=by
  have Y:#(Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000)<=2^(19*n/100000+19):=by
   have N:(Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000)⊆(Bᶜ.powerset.filter λZ=>#Z<=n/100000):=λZ hZ=>Q ⟨(J hZ).1,(J hZ).2.2⟩;exact (qk N).trans
    ((oo Bᶜ ((zt _))).trans (ol n))
  calc #(d B)<=∑Z∈Bᶜ.powerset.filter (λZ=>1<=#Z/\#Z<=n/100000),#(((O (Bᶜ \ Z)).filter λA=>#A<=435*n/1000/\#((Bᶜ \ Z)\A)<=435*n/1000).image
        λA=>(A,(Bᶜ \ Z)\A,Z)):=qq
   _<=∑_Z∈Bᶜ.powerset.filter (λZ=>1<=#Z/\#Z<=n/100000),2^(n-#B):=by
    apply qm;intro Z _
    calc _<=#(O (Bᶜ \ Z)):=j7.trans (qk (y9))
     _=2^#(Bᶜ \ Z):=qo _
     _<=2^(n-#B):=by
      apply y8;have h1:#(Bᶜ \ Z)<=#Bᶜ:=qk w3;have h2:#Bᶜ=n-#B:=by rw[jl,wt]
      omega
   _=#(Bᶜ.powerset.filter λZ=>1<=#Z/\#Z<=n/100000)*2^(n-#B):=by rw[qp,y7]
   _<=2^(19*n/100000+19)*2^(n-#B):=yd Y
 have U:∀t∈d B,#(e B t)*2^(q*(12*n/1000))<=6*2^n*2^(#B*(n-#B))*(4^(n/100000)*2^((n/100000)*n)):=by
  intro t ht;obtain⟨Z,hZ,l3⟩:=qg ht;obtain⟨hd,_,he⟩:=J hZ;obtain⟨A,hA,rfl⟩:=qi l3;obtain⟨hf,p,D⟩:=J hA;have h0:Disjoint A ((Bᶜ \ Z)\A):=disjoint_sdiff;have l5:#A+#((Bᶜ \ Z)\A)=#(Bᶜ \ Z):=by
   have:=j5 (q8 hf);omega
  have l6:#Bᶜ=n-#B:=by rw[jl,wt]
  have h3:#A+#((Bᶜ \ Z)\A)<=n-#B:=by have : #(Bᶜ \ Z)<=#Bᶜ:=qk w3;omega
  have h4:489*n/1000<=#A+#((Bᶜ \ Z)\A):=by have l7:Z⊆Bᶜ:=q8 hd;have lr:#(Bᶜ \ Z)=#Bᶜ - #Z:=qu l7;omega
  let f:=((O (A×ˢB))×ˢ(O (B×ˢ((Bᶜ \ Z)\A)))×ˢ(O (A×ˢ((Bᶜ \ Z)\A)))).filter λtr =>
   tr.2.2⊆vq A B ((Bᶜ \ Z)\A) tr.1 tr.2.1/\
   ¬g9 A B ((Bᶜ \ Z)\A) tr.1 tr.2.1 s/\
   3*n/1000<=#(gj A B tr.1)+#(gl A B ((Bᶜ \ Z)\A) tr.1 tr.2.1)+#(gk B ((Bᶜ \ Z)\A) tr.2.1)
  have u:#f*2^(q*(12*n/1000))<=6*2^n*2^(#B*(n-#B)):=by
   let y (S:l n):=
    ((O (A×ˢB))×ˢ(O (B×ˢ((Bᶜ \ Z)\A)))×ˢ(O (A×ˢ((Bᶜ \ Z)\A)))).filter λtr =>
     tr.2.2⊆vq A B ((Bᶜ \ Z)\A) tr.1 tr.2.1/\
     ¬g9 A B ((Bᶜ \ Z)\A) tr.1 tr.2.1 s/\S⊆gj A B tr.1
   let v (S:l n):=
    ((O (A×ˢB))×ˢ(O (B×ˢ((Bᶜ \ Z)\A)))×ˢ(O (A×ˢ((Bᶜ \ Z)\A)))).filter λtr =>
     tr.2.2⊆vq A B ((Bᶜ \ Z)\A) tr.1 tr.2.1/\
     ¬g9 A B ((Bᶜ \ Z)\A) tr.1 tr.2.1 s/\S⊆gk B ((Bᶜ \ Z)\A) tr.2.1
   let w (S:l n):=
    ((O (A×ˢB))×ˢ(O (B×ˢ((Bᶜ \ Z)\A)))×ˢ(O (A×ˢ((Bᶜ \ Z)\A)))).filter λtr =>
     tr.2.2⊆vq A B ((Bᶜ \ Z)\A) tr.1 tr.2.1/\S⊆gl A B ((Bᶜ \ Z)\A) tr.1 tr.2.1
   have hk:f⊆(A.powersetCard q).biUnion y ∪((((Bᶜ \ Z)\A).powersetCard q).biUnion v∪(B.powersetCard q).biUnion w):=by
    intro tr lg;obtain⟨b,o,i,r⟩:=J lg;have h5:q<=#(gj A B tr.1)\/q<=#(gk B ((Bᶜ \ Z)\A) tr.2.1)\/q<=#(gl A B ((Bᶜ \ Z)\A) tr.1 tr.2.1):=by dsimp only[q];omega
    rcases h5 with lh|li|lj
    . obtain⟨S,g,j⟩:=wl lh;exact yb (qh ⟨S,w8.mpr ⟨g.trans (y9),j⟩,Q ⟨b,o,i,g⟩⟩)
    . obtain⟨S,g,j⟩:=wl li;exact yc (yb (qh ⟨S,w8.mpr ⟨g.trans (y9),j⟩,Q ⟨b,o,i,g⟩⟩))
    . obtain⟨S,g,j⟩:=wl lj;exact yc (yc (qh ⟨S,w8.mpr ⟨g.trans (y9),j⟩,Q ⟨b,o,g⟩⟩))
   have m:2^(#B*(#A+#((Bᶜ \ Z)\A)))<=2^(#B*(n-#B)):=y8 (ye h3);have h6:#((A.powersetCard q).biUnion y)*2^(q*(12*n/1000))<=2*2^n*2^(#B*(n-#B)):=by
    calc _<=(∑S∈A.powersetCard q,#(y S))*2^(q*(12*n/1000)):=yd qq
     _=∑S∈A.powersetCard q,#(y S)*2^(q*(12*n/1000)):=wi _ _ _
     _<=∑_S∈A.powersetCard q,2*2^(#B*(n-#B)):=by apply qm;intro S hS;obtain⟨lk,j⟩:=w8.mp hS;rw[←j];exact (gm T hmac lk p D K).trans (wy 2 m)
     _=#(A.powersetCard q)*(2*2^(#B*(n-#B))):=by rw[qp,y7]
     _<=2^n*(2*2^(#B*(n-#B))):=by
      have hc:#(A.powersetCard q)<=2^n:=by
       calc #(A.powersetCard q)<=#(O A):=qk λX hX=>q9 (w8.mp hX).1
        _=2^#A:=qo A
        _<=2^n:=y8 ((zt A))
      exact yd hc
     _=2*2^n*2^(#B*(n-#B)):=by ring
   have h8:#((((Bᶜ \ Z)\A).powersetCard q).biUnion v)*2^(q*(12*n/1000))<=2*2^n*2^(#B*(n-#B)):=by
    calc _<=(∑S∈((Bᶜ \ Z)\A).powersetCard q,#(v S))*2^(q*(12*n/1000)):=yd qq
     _=∑S∈((Bᶜ \ Z)\A).powersetCard q,#(v S)*2^(q*(12*n/1000)):=wi _ _ _
     _<=∑_S∈((Bᶜ \ Z)\A).powersetCard q,2*2^(#B*(n-#B)):=by apply qm;intro S hS;obtain⟨ll,j⟩:=w8.mp hS;rw[←j];exact (gn T hmac ll p D K).trans (wy 2 m)
     _=#(((Bᶜ \ Z)\A).powersetCard q)*(2*2^(#B*(n-#B))):=by rw[qp,y7]
     _<=2^n*(2*2^(#B*(n-#B))):=by
      have hc:#(((Bᶜ \ Z)\A).powersetCard q)<=2^n:=by
       calc _<=#(O ((Bᶜ \ Z)\A)):=qk λX hX=>q9 (w8.mp hX).1
        _=2^#((Bᶜ \ Z)\A):=qo _
        _<=2^n:=y8 ((zt _))
      exact yd hc
     _=2*2^n*2^(#B*(n-#B)):=by ring
   have h9:#((B.powersetCard q).biUnion w)*2^(q*(12*n/1000))<=2*2^n*2^(#B*(n-#B)):=by
    calc _<=(∑S∈B.powersetCard q,#(w S))*2^(q*(12*n/1000)):=yd qq
     _=∑S∈B.powersetCard q,#(w S)*2^(q*(12*n/1000)):=wi _ _ _
     _<=∑_S∈B.powersetCard q,2*2^(#B*(n-#B)):=by
      apply qm;intro S hS;obtain⟨lm,j⟩:=w8.mp hS;have hw:#S<=10*n/1000:=by rw[j];dsimp only[q];omega
      have hl:2^(q*(12*n/1000))<=2^(#S*(80*n/1000)):=by rw[j];exact y8 (wy q (by omega))
      exact (ye hl).trans
       ((gp T hmac h0 lm hw p D K h4).trans
        (wy 2 m))
     _=#(B.powersetCard q)*(2*2^(#B*(n-#B))):=by rw[qp,y7]
     _<=2^n*(2*2^(#B*(n-#B))):=by
      have hc:#(B.powersetCard q)<=2^n:=by
       calc _<=#(O B):=qk λX hX=>q9 (w8.mp hX).1
        _=2^#B:=qo B
        _<=2^n:=y8 l4
      exact yd hc
     _=2*2^n*2^(#B*(n-#B)):=by ring
   have l8:=(qk hk).trans (qr _ _);have l9:=qr ((((Bᶜ \ Z)\A).powersetCard q).biUnion v) ((B.powersetCard q).biUnion w);have F:=wx (2^(q*(12*n/1000))) (l8.trans (za l9 _));rw[add_mul,add_mul] at F;linarith only[F,h6,h8,h9]
  have hm:∀P∈e B (A,(Bᶜ \ Z)\A,Z),(g1 P A B,g2 P B ((Bᶜ \ Z)\A),g3 P A ((Bᶜ \ Z)\A))∈f:=by intro P b;obtain⟨_,I,_,i,r⟩:=J b;exact Q ⟨q7 ⟨q9 (y9),q7 ⟨q9 (y9),q9 (y9)⟩⟩,g4 I A B _,i,r⟩
  have R:#(e B (A,(Bᶜ \ Z)\A,Z))<=#f*(4^#Z*2^(#Z*n)):=by
   rw[j0,←qz hm]
   calc _<=∑_tr∈f,4^#Z*2^(#Z*n):=by
         apply qm;intro⟨G,H,M⟩ _;rw[qp,y7,mul_one];have N:(e B (A,(Bᶜ \ Z)\A,Z)).filter
          (λP=>(g1 P A B,g2 P B ((Bᶜ \ Z)\A),g3 P A ((Bᶜ \ Z)\A))=(G,H,M))⊆
          (q1 n).filter (λP =>
           q4 P/\vf P A B ((Bᶜ \ Z)\A) Z/\
           g1 P A B=G/\g2 P B ((Bᶜ \ Z)\A)=H/\g3 P A ((Bᶜ \ Z)\A)=M):=by
          intro P b;obtain⟨ln,E⟩:=J b;obtain⟨_,I,c,_,_⟩:=J ln;simp only[yx] at E;exact Q ⟨ya,I,c,E.1,E.2.1,E.2.2⟩
         exact (qk N).trans (g5 A B _ Z G H M)
    _=#f*(4^#Z*2^(#Z*n)):=by rw[qp,y7]
  have hn:4^#Z*2^(#Z*n)<=4^(n/100000)*2^((n/100000)*n):=wz (y8 he)
   (y8 (wx n he))
  calc #(e B (A,(Bᶜ \ Z)\A,Z))*2^(q*(12*n/1000))<=(#f*(4^#Z*2^(#Z*n)))*2^(q*(12*n/1000)):=yd R
   _=(#f*2^(q*(12*n/1000)))*(4^#Z*2^(#Z*n)):=by ring
   _<=(6*2^n*2^(#B*(n-#B)))*(4^(n/100000)*2^((n/100000)*n)):=wz u hn
 have hx:19*n/100000+19+3+n+2*(n/100000)+(n/100000)*n+n+n/100 <=q*(12*n/1000):=by
  have la:99*n<=q*100000:=by dsimp only[q];omega
  have lb:119*n<=(12*n/1000)*10000:=by omega
  have ho:99*119*n*n<=q*(12*n/1000)*1000000000:=by
   calc 99*119*n*n=(99*n)*(119*n):=by ring
    _<=(q*100000)*((12*n/1000)*10000):=wz la lb
    _=q*(12*n/1000)*1000000000:=by ring
  have hs:(n/100000)*100000<=n:=y2 n 100000;have lc:(n/100000)*n*100000<=n*n:=by
   calc (n/100000)*n*100000=((n/100000)*100000)*n:=by ring
    _<=n*n:=wx n hs
  have ld:(19*n/100000)*100000<=19*n:=y2 _ _;have hy:(n/100)*100<=n:=y2 _ _;have le:10^7*n<=n*n:=wx n hn7;nlinarith only[ho,hs,lc,ld,hy,T,le]
 have hb:n+1<=2^n:=by have:=Nat.lt_two_pow_self (n:=n);omega
 have l0:4^(n/100000)=2^(2*(n/100000)):=by rw[yg];norm_num
 have l1:#((d B).biUnion (e B))*((n+1)*2^(n/100))*2^(q*(12*n/1000))<=(2^(n-#B)*2^(#B*(n-#B)))*2^(q*(12*n/1000)):=by
  have V:(∑t∈d B,#(e B t))*2^(q*(12*n/1000))<=#(d B)*(6*2^n*2^(#B*(n-#B))*(2^(2*(n/100000))*2^((n/100000)*n))):=by
   rw[wi,←l0]
   calc _<=∑_t∈d B,6*2^n*2^(#B*(n-#B))*(4^(n/100000)*2^((n/100000)*n)):=qm U
    _=_:=by rw[qp,y7]
  calc #((d B).biUnion (e B))*((n+1)*2^(n/100))*2^(q*(12*n/1000))=#((d B).biUnion (e B))*2^(q*(12*n/1000))*((n+1)*2^(n/100)):=by ring
   _<=((∑t∈d B,#(e B t))*2^(q*(12*n/1000)))*(2^n*2^(n/100)):=wz (yd qq) (yd hb)
   _<=(#(d B)*(2^3*2^n*2^(#B*(n-#B))*(2^(2*(n/100000))*2^((n/100000)*n))))*(2^n*2^(n/100)):=by
    have ls:6<=2^3:=by norm_num
    exact yd (V.trans (by gcongr))
   _<=((2^(19*n/100000+19)*2^(n-#B))*(2^3*2^n*2^(#B*(n-#B))*(2^(2*(n/100000))*2^((n/100000)*n))))*(2^n*2^(n/100)):=by gcongr
   _=(2^(n-#B)*2^(#B*(n-#B)))*2^(19*n/100000+19+3+n+2*(n/100000)+(n/100000)*n+n+n/100):=by simp only[yf];ring
   _<=(2^(n-#B)*2^(#B*(n-#B)))*2^(q*(12*n/1000)):=ye (y8 hx)
 exact zy l1 (by positivity)
have l2:#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\3*n/1000<=#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)))*((n+1)*2^(n/100))<=
 (n+1)*q5 n:=by
 calc _<=(∑B∈k,#((d B).biUnion (e B)))*((n+1)*2^(n/100)):=yd ((qk hv).trans qq)
  _=∑B∈k,#((d B).biUnion (e B))*((n+1)*2^(n/100)):=wi _ _ _
  _<=∑B∈k,2^(n-#B)*2^(#B*(n-#B)):=qm L
  _<=(n+1)*q5 n:=gf k
exact ka (by linarith only[l2]) (Nat.succ_pos n)}
inductive _zS162|mk
lemma gr {n:ℕ} (f:10^5<=n): n+1<=2^(n/1000):=by{
have d:∀m:ℕ,100<=m->1000*(m+1)<=2^m:=by
 intro m e;induction m,e using Nat.le_induction with
 |base=>norm_num
 |succ k hk ih =>
  rw[pow_succ];omega
have g:=d (n/1000) (by omega);omega}
lemma gs {n:ℕ} {R:Fin n->Fin n->Prop} {U:l n} {M:q0 n} (h:let V:=M.biUnion λp=>({p.1,p.2}:l n);
 V⊆U/\#V<=2*#M/\∀u∈U\V,∀v∈U\V,u≠v->¬R u v):
 ∀u∈U,∀v∈U,u≠v->R u v->(∃p∈M,u=p.1\/u=p.2)\/(∃p∈M,v=p.1\/v=p.2):=by{
intro u m v o j q;by_contra d;push Not at d;have e:∀x,(∀p∈M,x≠p.1/\x≠p.2)->x∉M.biUnion λp=>({p.1,p.2}:l n):=by
 intro x k i;obtain⟨p,f,g⟩:=qg i;simp only[w5,w6] at g;rcases g with rfl|rfl
 . exact (k p f).1 rfl
 . exact (k p f).2 rfl
exact h.2.2 u (qb ⟨m,e u d.1⟩)
 v (qb ⟨o,e v d.2⟩) j q}
def gu {n:ℕ} (A B C:l n) (G_AB G_BC:q0 n) (sig:Fin 4 × l n × l n × l n):Prop:=
 let (t,SA,SB,SC):=sig
 SA⊆A/\SB⊆B/\SC⊆C/\
 (t.val=0->SA.Nonempty/\(∀a∈SA,∀y∈B,(a,y)∈G_AB->y∈SB)/\(∀y∈SB,∀c∈C,(y,c)∈G_BC->c∈SC))/\
 (t.val=1->SC.Nonempty/\(∀a∈A,∀y∈SB,(a,y)∈G_AB->a∈SA)/\(∀y∈B,∀c∈SC,(y,c)∈G_BC->y∈SB))/\
 (t.val=2->SB.Nonempty/\SC.Nonempty/\(∀a∈A,∀y∈SB,(a,y)∈G_AB->a∈SA)/\(∀y∈SB,∀c∈SC,(y,c)∈G_BC))/\
 (t.val=3->SA.Nonempty/\SB.Nonempty/\(∀a∈SA,∀y∈SB,(a,y)∈G_AB)/\(∀y∈SB,∀c∈C,(y,c)∈G_BC->c∈SC))
noncomputable def gv {n:ℕ} (P:Rel n) (A B C:l n) (z:Fin n): Fin 4 × l n × l n × l n:=by{
classical
exact if (∃a∈A,P z a=true)/\∀w∈A∪B∪C,P w z=false then (⟨0,by omega⟩,A.filter (λa=>P z a=true),B.filter (λy=>P z y=true),C.filter (λc=>P z c=true))
else if (∃c∈C,P c z=true)/\∀w∈A∪B∪C,P z w=false then (⟨1,by omega⟩,A.filter (λa=>P a z=true),B.filter (λy=>P y z=true),C.filter (λc=>P c z=true))
else if (∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false) then (⟨2,by omega⟩,A.filter (λa=>P a z=true),B.filter (λy=>P y z=true),C.filter (λc=>P z c=true))
else (⟨3,by omega⟩,A.filter (λa=>P a z=true),B.filter (λy=>P z y=true),C.filter (λc=>P z c=true))}
lemma gw {n:ℕ} {P:Rel n} (d:q4 P) {A B C Z:l n} (g:vf P A B C Z) {z:Fin n} (t:z∈Z): gu A B C (g1 P A B) (g2 P B C) (gv P A B C z):=by{
classical
have u:=vh d g t;unfold gv;split_ifs with h0 h1 h2
. refine⟨y9,y9,y9,?_,?_,?_,?_⟩
  . intro _;obtain⟨⟨a,e,j⟩,_⟩:=h0;refine⟨⟨a,Q ⟨e,j⟩⟩,λa' ha' y hy hay=>?_,λy hy c f hyc=>?_⟩
    . exact Q ⟨hy,d.1.2 z a' y (J ha').2 (J hay).2⟩
    . exact Q ⟨f,d.1.2 z y c (J hy).2 (J hyc).2⟩
  . intro h;cases h
  . intro h;cases h
  . intro h;cases h
. refine⟨y9,y9,y9,?_,?_,?_,?_⟩
  . intro h;cases h
  . intro _;obtain⟨⟨c,f,k⟩,_⟩:=h1;refine⟨⟨c,Q ⟨f,k⟩⟩,λa e y hy hay=>?_,λy hy c' hc' hyc=>?_⟩
    . exact Q ⟨e,d.1.2 a y z (J hay).2 (J hy).2⟩
    . exact Q ⟨hy,d.1.2 y c' z (J hyc).2 (J hc').2⟩
  . intro h;cases h
  . intro h;cases h
. refine⟨y9,y9,y9,?_,?_,?_,?_⟩
  . intro h;cases h
  . intro h;cases h
  . intro _;obtain⟨⟨b,i,m⟩,⟨c,f,o⟩,_,_⟩:=h2;refine⟨⟨b,Q ⟨i,m⟩⟩,⟨c,Q ⟨f,o⟩⟩,λa e y hy hay=>?_,λy hy c' hc'=>?_⟩
    . exact Q ⟨e,d.1.2 a y z (J hay).2 (J hy).2⟩
    . exact Q ⟨q7 ⟨(J hy).1,(J hc').1⟩,
       d.1.2 y z c' (J hy).2 (J hc').2⟩
  . intro h;cases h
. have v:(∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\
   (∀w∈B∪C,P w z=false)/\(∀a∈A,P z a=false):=by
   rcases u with h|h|h|h
   . exact yj h h0
   . exact yj h h1
   . exact yj h h2
   . exact h
  refine⟨y9,y9,y9,?_,?_,?_,?_⟩
  . intro h;cases h
  . intro h;cases h
  . intro h;cases h
  . intro _;obtain⟨⟨a,e,q⟩,⟨b,i,r⟩,_,_⟩:=v;refine⟨⟨a,Q ⟨e,q⟩⟩,⟨b,Q ⟨i,r⟩⟩,λa' ha' y hy=>?_,λy hy c f hyc=>?_⟩
    . exact Q ⟨q7 ⟨(J ha').1,(J hy).1⟩,
       d.1.2 a' z y (J ha').2 (J hy).2⟩
    . exact Q ⟨f,d.1.2 z y c (J hy).2 (J hyc).2⟩}
def gx {n:ℕ} (B_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=sig.1.val=2/\sig.2.2.1⊆B_bad
def gy {n:ℕ} (B_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=sig.1.val=3/\sig.2.2.1⊆B_bad
def gz {n:ℕ} (C A_bad B_bad C_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=¬gy B_bad sig/\(sig.1.val=0\/sig.1.val=3)/\sig.2.1⊆A_bad/\C\sig.2.2.2⊆C_bad
def b5 {n:ℕ} (A A_bad B_bad C_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=¬gx B_bad sig/\(sig.1.val=1\/sig.1.val=2)/\A\sig.2.1⊆A_bad/\sig.2.2.2⊆C_bad
def b6 {n:ℕ} (A B C:l n) (G_AB G_BC:q0 n) (A_bad B_bad C_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=gu A B C G_AB G_BC sig/\¬gx B_bad sig/\¬gy B_bad sig/\¬gz C A_bad B_bad C_bad sig/\¬b5 A A_bad B_bad C_bad sig
open Classical in
open Classical in
lemma b7 {n:ℕ} (a6:10^7<=n) {A B C:l n} {g e:q0 n} (lw:#A<=435*n/1000) (lx:#C<=435*n/1000) (as:49*n/100<=#B) (au:#B<=51*n/100) (a7:#A+#C<=n-#B) (P:¬g9 A B C g e (4*n/1000)) (a3:#(gj A B g)+#(gl A B C g e)+#(gk B C e) < 3*n/1000) (t:Fin 4) (a4:t.val=0\/t.val=2): #((O A×ˢO B×ˢO C).filter λabc =>
 b6 A B C g e (gj A B g) (gl A B C g e) (gk B C e) (t,abc))<=
 4*2^(480*n/1000):=by{
classical
let s:=4*n/1000;let d:=gj A B g;let q:=gl A B C g e;let f:=gk B C e;have hfew':#d+#q+#f < 3*n/1000:=a3;have av:#A<=n:=(zt A);have aw:#B<=n:=(zt B);have ax:#C<=n:=(zt C);have E:n+1<=2^(n/1000):=gr (ym (by norm_num) a6);have j:∀X:l n,#((O X).filter λS=>#S < s)<=2^(10*n/250+10):=by
 intro X;have l0:((O X).filter λS=>#S < s)⊆((O X).filter λS=>#S<=n/250):=λS hS=>Q ⟨(J hS).1,by dsimp only[s] at hS;have:=(J hS).2;omega⟩
 exact (qk l0).trans
  ((oo X ((zt X))).trans (oj n))
have i:∀X:l n,#((O X).filter λS=>#(X\S) < s)<=2^(10*n/250+10):=by
 intro X;have a5:#((O X).filter λS=>#(X\S) < s)<=#((O X).filter λT=>#T < s):=by
  refine qy (λS=>X\S) ?_ ?_
  . intro S hS;obtain⟨r,z⟩:=J hS;exact Q ⟨q9 w3,z⟩
  . intro S1 h1 S2 h2 h6;have lc:S1⊆X:=q8 (J h1).1;have ld:S2⊆X:=q8 (J h2).1;dsimp only at h6;rw[←Finset.sdiff_sdiff_eq_self lc,←Finset.sdiff_sdiff_eq_self ld,h6]
 exact a5.trans (j X)
have hu:∀(X Y:l n),Y⊆X->#((O X).filter λS=>X\S⊆Y)<=2^#Y:=by
 intro X Y _;have h1:#((O X).filter λS=>X\S⊆Y)<=#(O Y):=by
  refine qy (λS=>X\S)
   (λS hS=>q9 (J hS).2) ?_
  intro S1 h1 S2 h2 h6;have lc:S1⊆X:=q8 (J h1).1;have ld:S2⊆X:=q8 (J h2).1;dsimp only at h6;rw[←Finset.sdiff_sdiff_eq_self lc,←Finset.sdiff_sdiff_eq_self ld,h6]
 exact h1.trans (by rw[qo])
have h5:∀(X K:l n),K⊆X->#((O X).filter λS=>K⊆S)<=2^(#X-#K):=by
 intro X K ln;have h1:#((O X).filter λS=>K⊆S)<=#(O (X\K)):=by
  refine qy (λS=>S\K)
   (λS hS=>q9 (ji (q8 (J hS).1) (j8 _))) ?_
  intro S1 h1 S2 h2 h6;have a8:K⊆S1:=(J h1).2;have a9:K⊆S2:=(J h2).2;dsimp only at h6;rw[←sdiff_union_of_subset a8,←sdiff_union_of_subset a9,h6]
 exact h1.trans (by rw[qo,qu ln])
have v:∀(X K:l n),K⊆X->#((O X).filter λS=>Disjoint S K)<=2^(#X-#K):=by
 intro X K ln;have l0:((O X).filter λS=>Disjoint S K)⊆(O (X\K)):=λS hS=>by
  obtain⟨r,hd⟩:=J hS;rw[wc];intro x hx;exact qb ⟨q8 r hx,qv.mp hd hx⟩
 exact (qk l0).trans (by rw[qo,qu ln])
have R:∀{X Y:l n},X⊆A->Y⊆B->(∀a∈X,∀y∈Y,(a,y)∉g)->#X < s\/#Y < s:=by intro X Y lo hf l2;by_contra m;push Not at m;obtain⟨S,r,hg⟩:=wl m.1;obtain⟨T,F,hh⟩:=wl m.2;exact P (yh ⟨S,T,r.trans lo,F.trans hf,hg,hh,yh λa ha y o=>l2 a (r ha) y (F o)⟩)
have a1:∀{X Y:l n},X⊆A->Y⊆B->(∀a∈X,∀y∈Y,(a,y)∈g)->#X < s\/#Y < s:=by intro X Y lo hf lp;by_contra m;push Not at m;obtain⟨S,r,hg⟩:=wl m.1;obtain⟨T,F,hh⟩:=wl m.2;exact P (yh ⟨S,T,r.trans lo,F.trans hf,hg,hh,yi λa ha y o=>lp a (r ha) y (F o)⟩)
have U:∀{Y X:l n},Y⊆B->X⊆C->(∀y∈Y,∀c∈X,(y,c)∉e)->#Y < s\/#X < s:=by intro Y X hf lq l2;by_contra m;push Not at m;obtain⟨T,F,hh⟩:=wl m.1;obtain⟨S,r,hg⟩:=wl m.2;exact P (yi ⟨T,S,F.trans hf,r.trans lq,hh,hg,yh λy o c hc=>l2 y (F o) c (r hc)⟩)
have hv:∀{Y X:l n},Y⊆B->X⊆C->(∀y∈Y,∀c∈X,(y,c)∈e)->#Y < s\/#X < s:=by intro Y X hf lq lp;by_contra m;push Not at m;obtain⟨T,F,hh⟩:=wl m.1;obtain⟨S,r,hg⟩:=wl m.2;exact P (yi ⟨T,S,F.trans hf,r.trans lq,hh,hg,yi λy o c hc=>lp y (F o) c (r hc)⟩)
let lf:=(O A×ˢO B×ˢO C).filter λabc =>
 b6 A B C g e d q f (t,abc)
change #lf<=4*2^(480*n/1000);rcases t with ⟨tv,ay⟩
rcases a4 with rfl|rfl
·
 let lg:=(A\d).biUnion λa =>
  ((O A).filter λSA=>#SA < s)×ˢ
  ((O B).filter λSB=>(B.filter λy=>(a,y)∈g)⊆SB)×ˢ
  ((O C).filter λSC=>#(C\SC) < s)
 let hw:=O A×ˢ((O B).filter λSB=>#(B\SB) < s)×ˢ
  ((O C).filter λSC=>C\SC⊆f)
 let hz:=(C\f).biUnion λc =>
  (O d)×ˢ
  ((O B).filter λSB=>Disjoint SB (B.filter λy=>(y,c)∈e))×ˢ
  ((O C).filter λSC=>#(C\SC) < s)
 let hi:=O d×ˢ((O B).filter λSB=>#SB < s)×ˢO C;have ly:lf⊆lg∪(hw∪(hz∪hi)):=by
  intro⟨SA,SB,SC⟩ l3;obtain⟨hP,l4,_,_,lr,_⟩:=J l3;obtain⟨h7,b,H,h0,_,_,_⟩:=l4;obtain⟨_,k,G⟩:=h0 rfl;have I:¬(SA⊆d/\C\SC⊆f):=λ⟨h1,h2⟩=>
   lr ⟨λh=>by dsimp only[gy] at h;omega,yh rfl,h1,h2⟩
  by_cases w:SA⊆d
  . have V:¬(C\SC⊆f):=λh2=>I ⟨w,h2⟩;rw[yu] at V;obtain⟨c,ls,p⟩:=V;have W:c∈C:=(qa ls).1;have h3:c∉SC:=(qa ls).2;have hn:Disjoint SB (B.filter λy=>(y,c)∈e):=by
     rw[qv];intro y M al;exact h3 (G y M c W (J al).2)
    by_cases ho:s<=#SB
    . apply qf;apply qf;apply qe;have hp:#(C\SC) < s:=by
       have hq:=U b w3 λy o c' hc' hG =>
        (qa hc').2 (G y o c' (qa hc').1 hG)
       omega
      exact qh ⟨c,qb ⟨W,p⟩,q7 ⟨q9 w,q7 ⟨Q ⟨q9 b,hn⟩,Q ⟨q9 H,hp⟩⟩⟩⟩
    . apply qf;apply qf;apply qf;exact q7 ⟨q9 w,q7 ⟨Q ⟨q9 b,yn ho⟩,q9 H⟩⟩
  . rw[yu] at w;obtain⟨a,lt,u⟩:=w;have hj:a∈A:=h7 lt;have hk:B.filter (λy=>(a,y)∈g)⊆SB:=λy o =>
     k a lt y (J o).1 (J o).2
    have lh:#B/4 < vt g B a:=by by_contra D;push Not at D;exact u (Q ⟨hj,yh D⟩)
    have li:s<=#SB:=by
     have:=qk hk
     dsimp only[vt] at lh;dsimp only[s];omega
    by_cases lj:s<=#(B\SB)
    . apply qe;have lz:#SA < s:=by
       have hq:=R h7 w3 λa' ha' y o hG =>
        (qa o).2 (k a' ha' y (qa o).1 hG)
       omega
      have hp:#(C\SC) < s:=by
       have hq:=U b w3 λy o c' hc' hG =>
        (qa hc').2 (G y o c' (qa hc').1 hG)
       omega
      exact qh ⟨a,qb ⟨hj,u⟩,q7 ⟨Q ⟨q9 h7,lz⟩,q7 ⟨Q ⟨q9 b,hk⟩,Q ⟨q9 H,hp⟩⟩⟩⟩
    . apply qf;apply qe;have la:C\SC⊆f:=by
       intro c hc;obtain⟨W,h3⟩:=qa hc;have l1:B.filter (λy=>(y,c)∈e)⊆B\SB:=λy o =>
        qb ⟨(J o).1,λM =>
         h3 (G y M c W (J o).2)⟩
       have lb:vu e B c < s:=(qk l1).trans_lt (yn lj);exact Q ⟨W,yh (by dsimp only[s] at lb;omega)⟩
      exact q7 ⟨q9 h7,q7 ⟨Q ⟨q9 b,yn lj⟩,Q ⟨q9 H,la⟩⟩⟩
 have aa:#lg<=2^(480*n/1000):=by
  calc #lg<=∑a∈A\d,(#((O A).filter λSA=>#SA < s)*(#((O B).filter λSB=>(B.filter λy=>(a,y)∈g)⊆SB)*#((O C).filter λSC=>#(C\SC) < s))):=by refine qq.trans (qm λa _=>?_);rw[qn,qn]
   _<=∑_a∈A\d,2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10)):=by
    apply qm;intro a ha;obtain⟨hj,u⟩:=qa ha;have L:#B/4<=vt g B a:=by by_contra z;push Not at z;exact u (Q ⟨hj,yh z.le⟩)
    refine wz (j A) (wz ?_ (i C));exact (h5 B _ (y9)).trans (y8 (by dsimp only[vt] at L;omega))
   _=#(A\d)*(2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10))):=by rw[qp,y7]
   _<=2^(n/1000)*(2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10))):=by have D:#(A\d)<=n+1:=((zt _)).trans (y4 n);exact yd (D.trans E)
   _=2^(n/1000+(10*n/250+10)+(#B-#B/4)+(10*n/250+10)):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have ab:#hw<=2^(480*n/1000):=by
  calc #hw=2^#A*(#((O B).filter λSB=>#(B\SB) < s)*#((O C).filter λSC=>C\SC⊆f)):=by simp only[hw,qn,qo]
   _<=2^(435*n/1000)*(2^(10*n/250+10)*2^#f):=wz (y8 lw)
    (wz (i B) (hu C f (y9)))
   _=2^(435*n/1000+(10*n/250+10)+#f):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have ac:#hz<=2^(480*n/1000):=by
  calc #hz<=∑c∈C\f,(2^#d *(#((O B).filter λSB=>Disjoint SB (B.filter λy=>(y,c)∈e))*#((O C).filter λSC=>#(C\SC) < s))):=by refine qq.trans (qm λc _=>?_);rw[qn,qn,qo]
   _<=∑_c∈C\f,2^#d*(2^(#B-#B/4)*2^(10*n/250+10)):=by
    apply qm;intro c hc;obtain⟨W,p⟩:=qa hc;have L:#B/4<=vu e B c:=by by_contra z;push Not at z;exact p (Q ⟨W,yh z.le⟩)
    refine ye (wz ?_ (i C));exact (v B _ (y9)).trans (y8 (by dsimp only[vu] at L;omega))
   _=#(C\f)*(2^#d*(2^(#B-#B/4)*2^(10*n/250+10))):=by rw[qp,y7]
   _<=2^(n/1000)*(2^#d*(2^(#B-#B/4)*2^(10*n/250+10))):=by have D:#(C\f)<=n+1:=((zt _)).trans (y4 n);exact yd (D.trans E)
   _=2^(n/1000+#d+(#B-#B/4)+(10*n/250+10)):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have ad:#hi<=2^(480*n/1000):=by
  calc #hi=2^#d*(#((O B).filter λSB=>#SB < s)*2^#C):=by simp only[hi,qn,qo]
   _<=2^#d*(2^(10*n/250+10)*2^(435*n/1000)):=ye (wz (j B) (y8 lx))
   _=2^(#d+(10*n/250+10)+435*n/1000):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have lk:=(qk ly).trans (qr _ _);have ll:=qr hw (hz∪hi);have ae:=qr hz hi;linarith only[lk,ll,ae,aa,ab,ac,ad]
·
 let lm:=(B\q).biUnion λy =>
  ((O A).filter λSA=>(A.filter λa=>(a,y)∈g)⊆SA)×ˢ
  ((O B).filter λSB=>#SB < s)×ˢ
  (O (C.filter λc=>(y,c)∈e))
 let l6:=(A\d).biUnion λa =>
  ((O A).filter λSA=>#(A\SA) < s)×ˢ
  ((O B).filter λSB=>Disjoint SB (B.filter λy=>(a,y)∈g))×ˢ
  ((O C).filter λSC=>#SC < s)
 let l7:=(C\f).biUnion λc =>
  ((O A).filter λSA=>#(A\SA) < s)×ˢ
  (O (B.filter λy=>(y,c)∈e))×ˢ
  ((O C).filter λSC=>#SC < s)
 have a0:lf⊆lm∪(l6∪l7):=by
  intro⟨SA,SB,SC⟩ l3;obtain⟨_,l4,hl,_,_,lu⟩:=J l3;obtain⟨h7,b,H,_,_,h2,_⟩:=l4;obtain⟨_,_,k,N⟩:=h2 rfl;have Z:¬(SB⊆q):=λh=>hl ⟨rfl,h⟩;rw[yu] at Z;obtain⟨y,M,hs⟩:=Z;by_cases ho:#SB < s
  . apply qe;exact qh ⟨y,qb ⟨b M,hs⟩,q7 ⟨Q ⟨q9 h7,λa ha=>k a (J ha).1 y M (J ha).2⟩,q7 ⟨Q ⟨q9 b,ho⟩,q9 λc hc=>Q ⟨H hc,N y M c hc⟩⟩⟩⟩
  . have li:s<=#SB:=le_of_not_gt ho;have l8:#(A\SA) < s:=by
     have hq:=R w3 b λa ha y' hm hG =>
      (qa ha).2 (k a (qa ha).1 y' hm hG)
     omega
    have l9:#SC < s:=by have hq:=hv b H N;omega
    have I:¬(A\SA⊆d/\SC⊆f):=λ⟨h1',h2'⟩=>
     lu ⟨hl,yi rfl,h1',h2'⟩
    by_cases hr:A\SA⊆d
    . have V:¬(SC⊆f):=λh=>I ⟨hr,h⟩;rw[yu] at V;obtain⟨c,lv,p⟩:=V;apply qf;apply qf;exact qh ⟨c,qb ⟨H lv,p⟩,q7 ⟨Q ⟨q9 h7,l8⟩,q7 ⟨q9 λy' hm =>
       Q ⟨b hm,N y' hm c lv⟩,
       Q ⟨q9 H,l9⟩⟩⟩⟩
    . rw[yu] at hr;obtain⟨a,l5,u⟩:=hr;apply qf;apply qe;have hn:Disjoint SB (B.filter λy'=>(a,y')∈g):=by
       rw[qv];intro y' hm hG;exact (qa l5).2 (k a (qa l5).1 y' hm (J hG).2)
      exact qh ⟨a,qb ⟨(qa l5).1,u⟩,q7 ⟨Q ⟨q9 h7,l8⟩,q7 ⟨Q ⟨q9 b,hn⟩,Q ⟨q9 H,l9⟩⟩⟩⟩
 have af:#lm<=2^(480*n/1000):=by
  calc #lm<=∑y∈B\q,(#((O A).filter λSA=>(A.filter λa=>(a,y)∈g)⊆SA)*(#((O B).filter λSB=>#SB < s)*#(O (C.filter λc=>(y,c)∈e)))):=by refine qq.trans (qm λy _=>?_);rw[qn,qn]
   _<=∑_y∈B\q,2^(#A+#C-(#A+#C)/ 4)*2^(10*n/250+10):=by
    apply qm;intro y o;obtain⟨am,hs⟩:=qa o;have an:(#A+#C)/ 4<=vu g A y+(#C-vt e C y):=by by_contra z;push Not at z;exact hs (Q ⟨am,yh z.le⟩)
    have ag:=h5 A (A.filter λa=>(a,y)∈g) (y9);have ah:#(O (C.filter λc=>(y,c)∈e))=2^vt e C y:=qo _;have ao:vu g A y<=#A:=qk (y9);have ap:vt e C y<=#C:=qk (y9)
    calc _<=2^(#A-vu g A y)*(2^(10*n/250+10)*2^vt e C y):=by rw[ah];exact wz ag (yd (j B))
     _=2^((#A-vu g A y)+vt e C y)*2^(10*n/250+10):=by rw[yf];ring
     _<=2^(#A+#C-(#A+#C)/ 4)*2^(10*n/250+10):=yd (y8 (by omega))
   _=#(B\q)*(2^(#A+#C-(#A+#C)/ 4)*2^(10*n/250+10)):=by rw[qp,y7]
   _<=2^(n/1000)*(2^(#A+#C-(#A+#C)/ 4)*2^(10*n/250+10)):=by have D:#(B\q)<=n+1:=((zt _)).trans (y4 n);exact yd (D.trans E)
   _=2^(n/1000+(#A+#C-(#A+#C)/ 4)+(10*n/250+10)):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have ai:#l6<=2^(480*n/1000):=by
  calc #l6<=∑a∈A\d,(#((O A).filter λSA=>#(A\SA) < s)*(#((O B).filter λSB=>Disjoint SB (B.filter λy=>(a,y)∈g))*#((O C).filter λSC=>#SC < s))):=by refine qq.trans (qm λa _=>?_);rw[qn,qn]
   _<=∑_a∈A\d,2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10)):=by
    apply qm;intro a ha;obtain⟨hj,u⟩:=qa ha;have L:#B/4<=vt g B a:=by by_contra z;push Not at z;exact u (Q ⟨hj,yh z.le⟩)
    refine wz (i A) (wz ?_ (j C));exact (v B _ (y9)).trans (y8 (by dsimp only[vt] at L;omega))
   _=#(A\d)*(2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10))):=by rw[qp,y7]
   _<=2^(n/1000)*(2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10))):=by have D:#(A\d)<=n+1:=((zt _)).trans (y4 n);exact yd (D.trans E)
   _=2^(n/1000+(10*n/250+10)+(#B-#B/4)+(10*n/250+10)):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have aj:#l7<=2^(480*n/1000):=by
  calc #l7<=∑c∈C\f,(#((O A).filter λSA=>#(A\SA) < s)*(#(O (B.filter λy=>(y,c)∈e))*#((O C).filter λSC=>#SC < s))):=by refine qq.trans (qm λc _=>?_);rw[qn,qn]
   _<=∑_c∈C\f,2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10)):=by
    apply qm;intro c hc;obtain⟨W,p⟩:=qa hc;have L:vu e B c<=#B-#B/4:=by by_contra a2;push Not at a2;exact p (Q ⟨W,yi a2.le⟩)
    refine wz (i A) (wz ?_ (j C));rw[qo];exact y8 L
   _=#(C\f)*(2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10))):=by rw[qp,y7]
   _<=2^(n/1000)*(2^(10*n/250+10)*(2^(#B-#B/4)*2^(10*n/250+10))):=by have D:#(C\f)<=n+1:=((zt _)).trans (y4 n);exact yd (D.trans E)
   _=2^(n/1000+(10*n/250+10)+(#B-#B/4)+(10*n/250+10)):=by simp only[yf];ring
   _<=2^(480*n/1000):=y8 (by omega)
 have lk:=(qk a0).trans (qr _ _);have ll:=qr l6 l7;linarith only[lk,ll,af,ai,aj]}
open Classical in
lemma b8 {n:ℕ} (L:10^7<=n) {A B C:l n} {d e:q0 n} (q:#A<=435*n/1000) (r:#C<=435*n/1000) (M:49*n/100<=#B) (N:#B<=51*n/100) (E:#A+#C<=n-#B) (o:¬g9 A B C d e (4*n/1000)) (P:#(gj A B d)+#(gl A B C d e)+#(gk B C e) < 3*n/1000): #((q3×ˢO A×ˢO B×ˢO C).filter λsig =>
 b6 A B C d e (gj A B d) (gl A B C d e) (gk B C e) sig)<=
 2^(484*n/1000):=by{
classical
let s:=4*n/1000;let f:=gj A B d;let i:=gl A B C d e;let j:=gk B C e;let G_AB':=e.image Prod.swap;let G_BC':=d.image Prod.swap;have hmem_AB':∀c y,(c,y)∈G_AB'<->(y,c)∈e:=λc y=>by
 simp only[G_AB',wh,Prod.exists,Prod.swap_prod_mk,yx];exact⟨λ⟨a,b,h,D,G⟩=>D ▸ G ▸ h,λh=>⟨y,c,h,rfl,rfl⟩⟩
have hmem_BC':∀y a,(y,a)∈G_BC'<->(a,y)∈d:=λy a=>by
 simp only[G_BC',wh,Prod.exists,Prod.swap_prod_mk,yx];exact⟨λ⟨x,w,h,D,G⟩=>D ▸ G ▸ h,λh=>⟨a,y,h,rfl,rfl⟩⟩
have hbadA':gj C B G_AB'=j:=by
 ext c;simp only[gj,j,gk,wa];have k:vt G_AB' B c=vu e B c:=by dsimp only[vt,vu];congr 1;ext y;simp only[wa,hmem_AB']
 rw[k]
have hbadC':gk B A G_BC'=f:=by
 ext a;simp only[gk,f,gj,wa];have k:vu G_BC' B a=vt d B a:=by dsimp only[vt,vu];congr 1;ext y;simp only[wa,hmem_BC']
 rw[k]
have hbadB':gl C B A G_AB' G_BC'=i:=by
 ext y;simp only[gl,i,wa];have D:vu G_AB' C y=vt e C y:=by dsimp only[vt,vu];congr 1;ext c;simp only[wa,hmem_AB']
 have G:vt G_BC' A y=vu d A y:=by dsimp only[vt,vu];congr 1;ext a;simp only[wa,hmem_BC']
 rw[D,G];have hd:vt e C y<=#C:=qk (y9);have he:vu d A y<=#A:=qk (y9);constructor<;>rintro⟨hyB,h⟩<;>refine⟨hyB,?_⟩<;>rcases h with h|h
 . exact yi (by omega)
 . exact yh (by omega)
 . exact yi (by omega)
 . exact yh (by omega)
have hnoBad':¬g9 C B A G_AB' G_BC' (4*n/1000):=by
 rintro (⟨S,T,v,hTB,hSc,hTc,h⟩|⟨T,S,hTB,u,hTc,hSc,h⟩)
 . refine o (yi ⟨T,S,hTB,v,hTc,hSc,?_⟩);rcases h with h|h
   . exact yh λy hy c hc=>λhm=>h c hc y hy ((hmem_AB' c y).mpr hm)
   . exact yi λy hy c hc=>(hmem_AB' c y).mp (h c hc y hy)
 . refine o (yh ⟨S,T,u,hTB,hSc,hTc,?_⟩);rcases h with h|h
   . exact yh λa ha y hy=>λhm=>h y hy a ha ((hmem_BC' y a).mpr hm)
   . exact yi λa ha y hy=>(hmem_BC' y a).mp (h y hy a ha)
have hfew':#(gj C B G_AB')+#(gl C B A G_AB' G_BC')+#(gk B A G_BC') < 3*n/1000:=by rw[hbadA',hbadB',hbadC'];dsimp only[f,i,j];omega
let m:=(q3×ˢO A×ˢO B×ˢO C).filter λsig =>
 b6 A B C d e f i j sig
have H:∀t:Fin 4,#(m.filter λsig=>sig.1=t)<=4*2^(480*n/1000):=by
 intro⟨tv,U⟩;have R:#(m.filter λsig=>sig.1=⟨tv,U⟩)<=#((O A×ˢO B×ˢO C).filter λabc =>
  b6 A B C d e f i j (⟨tv,U⟩,abc)):=by
  refine qy Prod.snd ?_ ?_
  . intro⟨t',abc⟩ h5;obtain⟨h0,rfl⟩:=J h5;exact Q ⟨(q6 (J h0).1).2,(J h0).2⟩
  . intro⟨t1,abc1⟩ D ⟨t2,abc2⟩ G k;have e1:=(J D).2;have e2:=(J G).2;dsimp only at e1 e2 k;rw[e1,e2,k]
 suffices h4:#((O A×ˢO B×ˢO C).filter λabc =>
  b6 A B C d e f i j (⟨tv,U⟩,abc))<=4*2^(480*n/1000) from
  R.trans h4
 interval_cases tv
 . exact b7 L q r M N E o P ⟨0,by omega⟩ (yh rfl)
 . have I:#((O A×ˢO B×ˢO C).filter λabc =>
    b6 A B C d e f i j (⟨1,by omega⟩,abc))<=
    #((O C×ˢO B×ˢO A).filter λcba =>
    b6 C B A G_AB' G_BC' (gj C B G_AB') (gl C B A G_AB' G_BC') (gk B A G_BC')
     (⟨0,by omega⟩,cba)):=by
    refine qy (λp=>(p.2.2,p.2.1,p.1)) ?_ ?_
    . intro⟨SA,SB,SC⟩ hp;obtain⟨hP,K,_,_,_,V⟩:=J hp;obtain⟨u,F,v,_,D,_,_⟩:=K;obtain⟨X,h7,h8⟩:=D rfl;rw[mem_coe,wa,hbadA',hbadB',hbadC'];refine⟨q7 ⟨q9 v,q7 ⟨q9 F,q9 u⟩⟩,⟨v,F,u,λ_=>⟨X,λc hc y hy hG=>h8 y hy c hc ((hmem_AB' c y).mp hG),λy hy a ha hG=>h7 a ha y hy ((hmem_BC' y a).mp hG)⟩,λh=>by simp at h,λh=>by simp at h,λh=>by simp at h⟩,λh=>by dsimp only[gx] at h;omega,λh=>by dsimp only[gy] at h;omega,λ⟨_,_,hSCb,hASb⟩=>V ⟨λh=>by dsimp only[gx] at h;omega,yh rfl,hASb,hSCb⟩,λh=>by dsimp only[b5] at h;omega⟩
    . intro⟨a1,b1,c1⟩ _ ⟨a2,b2,c2⟩ _ k;simp only[yx] at k;obtain⟨rfl,rfl,rfl⟩:=k;rfl
   exact I.trans (b7 L r q M N (by omega) hnoBad' hfew' ⟨0,by omega⟩ (yh rfl))
 . exact b7 L q r M N E o P ⟨2,by omega⟩ (yi rfl)
 . have I:#((O A×ˢO B×ˢO C).filter λabc =>
    b6 A B C d e f i j (⟨3,by omega⟩,abc))<=
    #((O C×ˢO B×ˢO A).filter λcba =>
    b6 C B A G_AB' G_BC' (gj C B G_AB') (gl C B A G_AB' G_BC') (gk B A G_BC')
     (⟨2,by omega⟩,cba)):=by
    refine qy (λp=>(p.2.2,p.2.1,p.1)) ?_ ?_
    . intro⟨SA,SB,SC⟩ hp;obtain⟨hP,K,_,z,W,_⟩:=J hp;obtain⟨u,F,v,_,_,_,h3⟩:=K;obtain⟨Y,Z,h9,hb⟩:=h3 rfl;rw[mem_coe,wa,hbadA',hbadB',hbadC'];refine⟨q7 ⟨q9 v,q7 ⟨q9 F,q9 u⟩⟩,⟨v,F,u,λh=>by simp at h,λh=>by simp at h,λ_=>⟨Z,Y,λc hc y hy hG=>hb y hy c hc ((hmem_AB' c y).mp hG),λy hy a ha=>(hmem_BC' y a).mpr (h9 a ha y hy)⟩,λh=>by simp at h⟩,λ⟨_,hSBb⟩=>z ⟨rfl,hSBb⟩,λh=>by dsimp only[gy] at h;omega,λh=>by dsimp only[gz] at h;omega,λ⟨_,_,hCSb,hSAb⟩=>W ⟨z,yi rfl,hSAb,hCSb⟩⟩
    . intro⟨a1,b1,c1⟩ _ ⟨a2,b2,c2⟩ _ k;simp only[yx] at k;obtain⟨rfl,rfl,rfl⟩:=k;rfl
   exact I.trans (b7 L r q M N (by omega) hnoBad' hfew' ⟨2,by omega⟩ (yi rfl))
calc #m=∑t:Fin 4,#(m.filter λsig=>sig.1=t):=by
      rw[j0,←qz (g:=Prod.fst) (t:=yo)
       (λ_ _=>ya)]
      apply wj rfl;intro t _;rw[qp,y7,mul_one]
 _<=∑_t:Fin 4,4*2^(480*n/1000):=qm λt _=>H t
 _=16*2^(480*n/1000):=by rw[qp,wq,wt,y7];ring
 _=2^(480*n/1000+4):=by rw[yf];ring
 _<=2^(484*n/1000):=y8 (by omega)}
lemma b9 {n:ℕ} {f e:Rel n} {A B C Z:l n} (H:q4 f) (I:q4 e) (F:vf f A B C Z) (G:vf e A B C Z) {z:Fin n} (M:z∈Z) (d:gv f A B C z=gv e A B C z): ∀w∈A∪B∪C,f z w=e z w/\f w z=e w z:=by{
intro w p;have K:=vh H F M;have L:=vh I G M;dsimp only[gv] at d;by_cases v:(∃a∈A,f z a=true)/\∀w∈A∪B∪C,f w z=false
. rw[if_pos v] at d;by_cases g:(∃a∈A,e z a=true)/\∀w∈A∪B∪C,e w z=false
  . rw[if_pos g] at d;simp only[yx] at d;have r:f z w=e z w:=by
     rcases qc p with j|m
     . rcases qc j with o|q
       . have:=yw.mp d.2.1 w
         simp only[wa,o,z5] at this;exact z6.mpr this
       . have:=yw.mp d.2.2.1 w
         simp only[wa,q,z5] at this;exact z6.mpr this
     . have:=yw.mp d.2.2.2 w
       simp only[wa,m,z5] at this;exact z6.mpr this
    exact⟨r,by rw[v.2 w p,g.2 w p]⟩
  . rw[if_neg g] at d;split_ifs at d<;>(simp only[yx,yy] at d;omega)
. rw[if_neg v] at d;by_cases x:(∃c∈C,f c z=true)/\∀w∈A∪B∪C,f z w=false
  . rw[if_pos x] at d;by_cases g:(∃a∈A,e z a=true)/\∀w∈A∪B∪C,e w z=false
    . rw[if_pos g] at d;simp only[yx,yy] at d;omega
    . rw[if_neg g] at d;by_cases i:(∃c∈C,e c z=true)/\∀w∈A∪B∪C,e z w=false
      . rw[if_pos i] at d;simp only[yx] at d;have y:f w z=e w z:=by
         rcases qc p with j|m
         . rcases qc j with o|q
           . have:=yw.mp d.2.1 w
             simp only[wa,o,z5] at this;exact z6.mpr this
           . have:=yw.mp d.2.2.1 w
             simp only[wa,q,z5] at this;exact z6.mpr this
         . have:=yw.mp d.2.2.2 w
           simp only[wa,m,z5] at this;exact z6.mpr this
        exact⟨by rw[x.2 w p,i.2 w p],y⟩
      . rw[if_neg i] at d;split_ifs at d<;>(simp only[yx,yy] at d;omega)
  . rw[if_neg x] at d;by_cases t:(∃b∈B,f b z=true)/\(∃c∈C,f z c=true)/\(∀w∈A∪B,f z w=false)/\(∀c∈C,f c z=false)
    . rw[if_pos t] at d;by_cases g:(∃a∈A,e z a=true)/\∀w∈A∪B∪C,e w z=false
      . rw[if_pos g] at d;simp only[yx,yy] at d;omega
      . rw[if_neg g] at d;by_cases i:(∃c∈C,e c z=true)/\∀w∈A∪B∪C,e z w=false
        . rw[if_pos i] at d;simp only[yx,yy] at d;omega
        . rw[if_neg i] at d;by_cases k:(∃b∈B,e b z=true)/\(∃c∈C,e z c=true)/\(∀w∈A∪B,e z w=false)/\(∀c∈C,e c z=false)
          . rw[if_pos k] at d;simp only[yx] at d;rcases qc p with j|m
            . have y:f w z=e w z:=by
               rcases qc j with o|q
               . have:=yw.mp d.2.1 w
                 simp only[wa,o,z5] at this;exact z6.mpr this
               . have:=yw.mp d.2.2.1 w
                 simp only[wa,q,z5] at this;exact z6.mpr this
              exact⟨by rw[t.2.2.1 w j,k.2.2.1 w j],y⟩
            . have r:f z w=e z w:=by
               have:=yw.mp d.2.2.2 w
               simp only[wa,m,z5] at this;exact z6.mpr this
              exact⟨r,by rw[t.2.2.2 w m,k.2.2.2 w m]⟩
          . rw[if_neg k] at d;simp only[yx,yy] at d;omega
    . rw[if_neg t] at d;by_cases g:(∃a∈A,e z a=true)/\∀w∈A∪B∪C,e w z=false
      . rw[if_pos g] at d;simp only[yx,yy] at d;omega
      . rw[if_neg g] at d;by_cases i:(∃c∈C,e c z=true)/\∀w∈A∪B∪C,e z w=false
        . rw[if_pos i] at d;simp only[yx,yy] at d;omega
        . rw[if_neg i] at d;by_cases k:(∃b∈B,e b z=true)/\(∃c∈C,e z c=true)/\(∀w∈A∪B,e z w=false)/\(∀c∈C,e c z=false)
          . rw[if_pos k] at d;simp only[yx,yy] at d;omega
          . rw[if_neg k] at d;simp only[yx] at d;have D:(∀u∈B∪C,f u z=false)/\(∀a∈A,f z a=false):=by
             rcases K with h|h|h|h
             . exact yj h v
             . exact yj h x
             . exact yj h t
             . exact⟨h.2.2.1,h.2.2.2⟩
            have E:(∀u∈B∪C,e u z=false)/\(∀a∈A,e z a=false):=by
             rcases L with h|h|h|h
             . exact yj h g
             . exact yj h i
             . exact yj h k
             . exact⟨h.2.2.1,h.2.2.2⟩
            rcases qc p with j|m
            . rcases qc j with o|q
              . have y:f w z=e w z:=by
                 have:=yw.mp d.2.1 w
                 simp only[wa,o,z5] at this;exact z6.mpr this
                exact⟨by rw[D.2 w o,E.2 w o],y⟩
              . have r:f z w=e z w:=by
                 have:=yw.mp d.2.2.1 w
                 simp only[wa,q,z5] at this;exact z6.mpr this
                exact⟨r,by rw[D.1 w (yb q),E.1 w (yb q)]⟩
            . have r:f z w=e z w:=by
               have:=yw.mp d.2.2.2 w
               simp only[wa,m,z5] at this;exact z6.mpr this
              exact⟨r,by rw[D.1 w (yc m),E.1 w (yc m)]⟩}
open Classical in
def ba {n:ℕ} (P:Rel n) (A B C Z₀ ZA1 ZA2 ZB1 ZB2:l n) (G_AB G_BC:q0 n):Prop:=
 let A_bad:=gj A B G_AB
 let B_bad:=gl A B C G_AB G_BC
 let C_bad:=gk B C G_BC
 (∀z∈Z₀,b6 A B C G_AB G_BC A_bad B_bad C_bad (gv P A B C z))/\
 (∀z∈ZA1,gz C A_bad B_bad C_bad (gv P A B C z))/\
 (∀z∈ZA2,b5 A A_bad B_bad C_bad (gv P A B C z))/\
 (∀z∈ZB1,gx B_bad (gv P A B C z))/\
 (∀z∈ZB2,gy B_bad (gv P A B C z))
open Classical in
lemma bb {n:ℕ} (hn7:10^7<=n) {A B C L F K l1 l2:l n} {U W M_AC:q0 n} (h9:Disjoint F K) (_hdisj_B:Disjoint l1 l2) (_hdisj_AB:Disjoint (F∪K) (l1∪l2)) (_hdisj_0:Disjoint L ((F∪K)∪(l1∪l2))) (b1:Disjoint A C) (h76:#A<=435*n/1000) (h77:#C<=435*n/1000) (hBl:49*n/100<=#B) (hBu:#B<=51*n/100) (h42:489*n/1000<=#A+#C) (h43:#A+#C<=n-#B) (h28:#(L∪((F∪K)∪(l1∪l2)))<=n/100000) (h44:¬g9 A B C U W (4*n/1000)) (h94:#(gj A B U)+#(gl A B C U W)+#(gk B C W) < 3*n/1000):
 let Z:=L∪((F∪K)∪(l1∪l2))
 let hl:=gj A B U
 let hm:=gl A B C U W
 let hn:=gk B C W
 let t:=#hl+#hm+#hn
 let kA:=#(F∪K)
 let kB:=#(l1∪l2)
 let k0:=#L
 let k:=#Z;
 #((q1 n).filter λP =>
  q4 P/\vf P A B C Z/\
  g1 P A B=U/\g2 P B C=W/\g3 P A C=M_AC/\
  ba P A B C L F K l1 l2 U W)<=
  (n+1)^2*2^(kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)):=by{
classical
intro Z hl hm hn t kA kB k0 k;let ZA:=F∪K;let ZB:=l1∪l2;let Pos:=(q1 n).filter λP =>
 q4 P/\vf P A B C Z/\
 g1 P A B=U/\g2 P B C=W/\g3 P A C=M_AC/\
 ba P A B C L F K l1 l2 U W
let lj (P:Rel n) (u v:Fin n):Prop:=
 (u∈F/\v∈F/\P u v=true)\/
 (u∈K/\v∈K/\P u v=true)\/
 (u∈F/\v∈K/\P u v=false)
let au (P:Rel n) (u v:Fin n):Prop:=P u v=true;let ae (p:Fin n × Fin n):Fin 3:=
 if p.1∈F/\p.2∈F then ⟨1,by omega⟩
 else if p.1∈K/\p.2∈K then ⟨0,by omega⟩
 else ⟨2,by omega⟩
let lw (_:Fin n × Fin n):Fin 3:=⟨0,by omega⟩
have ak:∀P∈Pos,(∀u∈K,∀v∈F,P u v=false)/\(∀u∈l1,∀v∈l2,P u v=false)/\(∀u∈F,∀v∈ZB,P v u=false)/\(∀u∈K,∀v∈ZB,P u v=false):=by
 intro P hP;obtain⟨_,N,h25,h60,h61,_,⟨_,l6,l7,l8,ho⟩⟩:=J hP;have i:∀z∈Z,
  let h6:=gv P A B C z
  (h6.1.val=0->(∃a∈A,P z a=true)/\(∀w∈A∪B∪C,P w z=false)/\h6.2.2.1=B.filter (λy=>P z y=true))/\
  (h6.1.val=1->(∃c∈C,P c z=true)/\(∀w∈A∪B∪C,P z w=false)/\h6.2.2.1=B.filter (λy=>P y z=true))/\
  (h6.1.val=2->(∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false)/\h6.2.1=A.filter (λa=>P a z=true)/\h6.2.2.1=B.filter (λy=>P y z=true)/\h6.2.2.2=C.filter (λc=>P z c=true))/\
  (h6.1.val=3->(∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\(∀w∈B∪C,P w z=false)/\(∀a∈A,P z a=false)/\h6.2.1=A.filter (λa=>P a z=true)/\h6.2.2.1=B.filter (λy=>P z y=true)/\h6.2.2.2=C.filter (λc=>P z c=true)):=by
  intro z hz;have h4:=vh N h25 hz;dsimp only[gv];split_ifs with c0 c1 c2
  . exact⟨λ_=>⟨c0.1,c0.2,rfl⟩,λh=>by simp at h,λh=>by simp at h,λh=>by simp at h⟩
  . exact⟨λh=>by simp at h,λ_=>⟨c1.1,c1.2,rfl⟩,λh=>by simp at h,λh=>by simp at h⟩
  . exact⟨λh=>by simp at h,λh=>by simp at h,
     λ_=>⟨c2.1,c2.2.1,c2.2.2.1,c2.2.2.2,rfl,rfl,rfl⟩,λh=>by simp at h⟩
  . have c3:(∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\
     (∀w∈B∪C,P w z=false)/\(∀a∈A,P z a=false):=by
     rcases h4 with h|h|h|h
     . exact yj h c0
     . exact yj h c1
     . exact yj h c2
     . exact h
    exact⟨λh=>by simp at h,λh=>by simp at h,λh=>by simp at h,λ_=>⟨c3.1,c3.2.1,c3.2.2.1,c3.2.2.2,rfl,rfl,rfl⟩⟩
 have al:∀u∈F,u∈Z:=λu j=>yc (yb (yb j));have am:∀u∈K,u∈Z:=λu j=>yc (yb (yc j));have lx:∀u∈l1,u∈Z:=λu j=>yc (yc (yb j));have ly:∀u∈l2,u∈Z:=λu j=>yc (yc (yc j));refine⟨?_,?_,?_,?_⟩
 ·
  intro u j v hv;apply y6.mpr;intro ls;have h7:=i u (am u j);have X:=i v (al v hv);have an:∀w∈B∪C,P w v=false:=by
   rcases (l6 v hv).2.1 with h0|h3
   . intro w hw;exact (X.1 h0).2.1 w (by
      rcases qc hw with hb|hc
      . exact yb (yc hb)
      . exact yc hc)
   . exact (X.2.2.2 h3).2.2.1
  rcases (l7 u j).2.1 with R|S
  . obtain⟨c,hc,hcu⟩:=(h7.2.1 R).1;have a3:=N.1.2 c u v hcu ls;rw[an c (yc hc)] at a3;exact y5 a3
  . obtain⟨y,hy,hs⟩:=(h7.2.2.1 S).1;have hr:=N.1.2 y u v hs ls;rw[an y (yb hy)] at hr;exact y5 hr
 ·
  intro u j v hv;apply y6.mpr;intro ls;have h7:=i u (lx u j);have X:=i v (ly v hv);obtain⟨y,hy,hs⟩:=(h7.2.2.1 (l8 u j).1).1;have hr:=N.1.2 y u v hs ls;rw[(X.2.2.2 (ho v hv).1).2.2.1 y (yb hy)] at hr;exact y5 hr
 ·
  intro u j v hv;apply y6.mpr;intro hvu;have h7:=i u (al u j);rcases qc hv with Y|T
  . have X:=i v (lx v Y);obtain⟨y,hy,hr⟩:=(X.2.2.1 (l8 v Y).1).1;have hs:=N.1.2 y v u hr hvu;rcases (l6 u j).2.1 with h0|h3
    . rw[(h7.1 h0).2.1 y (yb (yc hy))] at hs;exact y5 hs
    . rw[(h7.2.2.2 h3).2.2.1 y (yb hy)] at hs;exact y5 hs
  . have X:=i v (ly v T);rcases (l6 u j).2.1 with h0|h3
    . obtain⟨a,ha,hav⟩:=(X.2.2.2 (ho v T).1).1;have hau:=N.1.2 a v u hav hvu;rw[(h7.1 h0).2.1 a (yb (yb ha))] at hau;exact y5 hau
    ·
      have lk:¬((gv P A B C u).2.2.1⊆hm):=λh=>(l6 u j).1 ⟨h3,h⟩;rw[yu] at lk;obtain⟨y,ai,b0⟩:=lk;rw[(h7.2.2.2 h3).2.2.2.2.2.1] at ai;obtain⟨I,huy⟩:=J ai;have hvy:=N.1.2 v u y hvu huy;have av:y∈(gv P A B C v).2.2.1:=by rw[(X.2.2.2 (ho v T).1).2.2.2.2.2.1];exact Q ⟨I,hvy⟩
      exact b0 ((ho v T).2 av)
 ·
  intro u j v hv;apply y6.mpr;intro ls;have h7:=i u (am u j);rcases qc hv with Y|T
  . have X:=i v (lx v Y);rcases (l7 u j).2.1 with R|S
    . obtain⟨c,hc,hcu⟩:=(h7.2.1 R).1;have a3:=N.1.2 c u v hcu ls;rw[(X.2.2.1 (l8 v Y).1).2.2.2.1 c hc] at a3;exact y5 a3
    . have lk:¬((gv P A B C u).2.2.1⊆hm):=λh=>(l7 u j).1 ⟨S,h⟩;rw[yu] at lk;obtain⟨y,ai,b0⟩:=lk;rw[(h7.2.2.1 S).2.2.2.2.2.1] at ai;obtain⟨I,hs⟩:=J ai;have hr:=N.1.2 y u v hs ls;have av:y∈(gv P A B C v).2.2.1:=by
       rw[(X.2.2.1 (l8 v Y).1).2.2.2.2.2.1];exact Q ⟨I,hr⟩
      exact b0 ((l8 v Y).2 av)
  . have X:=i v (ly v T);rcases (l7 u j).2.1 with R|S
    . obtain⟨c,hc,hcu⟩:=(h7.2.1 R).1;have a3:=N.1.2 c u v hcu ls;rw[(X.2.2.2 (ho v T).1).2.2.1 c (yc hc)] at a3;exact y5 a3
    . obtain⟨y,hy,hs⟩:=(h7.2.2.1 S).1;have hr:=N.1.2 y u v hs ls;rw[(X.2.2.2 (ho v T).1).2.2.1 y (yb hy)] at hr;exact y5 hr
let G:=(O (ZA×ˢZA)).filter λM=>ry (λ_ _=>True) ZA M;let H:=(O (ZB×ˢZB)).filter λM=>ry (λ_ _=>True) ZB M;let ld (MA MB:q0 n):=Pos.filter λP =>
 (∀p∈MA,lj P p.1 p.2)/\
 (∀u∈ZA,∀v∈ZA,u≠v->lj P u v->(∃p∈MA,u=p.1\/u=p.2)\/(∃p∈MA,v=p.1\/v=p.2))/\
 (∀p∈MB,au P p.1 p.2)/\
 (∀u∈ZB,∀v∈ZB,u≠v->au P u v->(∃p∈MB,u=p.1\/u=p.2)\/(∃p∈MB,v=p.1\/v=p.2))
have h78:Pos⊆(G×ˢH).biUnion λp=>ld p.1 p.2:=by
 intro P hP;obtain⟨MA,hi,h63⟩:=rz (lj P) ZA;obtain⟨MB,hj,h64⟩:=rz (au P) ZB;have h79:MA∈G:=Q ⟨q9 λp d =>
  q7 ⟨(hi.1 p d).1,(hi.1 p d).2.1⟩,
  ⟨λp d=>⟨(hi.1 p d).1,(hi.1 p d).2.1,(hi.1 p d).2.2.1,trivial⟩,hi.2⟩⟩
 have h80:MB∈H:=Q ⟨q9 λp d =>
  q7 ⟨(hj.1 p d).1,(hj.1 p d).2.1⟩,
  ⟨λp d=>⟨(hj.1 p d).1,(hj.1 p d).2.1,(hj.1 p d).2.2.1,trivial⟩,hj.2⟩⟩
 exact qh ⟨(MA,MB),q7 ⟨h79,h80⟩,Q ⟨hP,λp d=>(hi.1 p d).2.2.2,gs h63,λp d=>(hj.1 p d).2.2.2,gs h64⟩⟩
have aw:∀MA∈G,∀MB∈H,#(ld MA MB)<=3^(#MA*#B)*2^((kA-2*#MA)*#B)*(3^(#MB*(#A+#C))*2^((kB-2*#MB)*(#A+#C)))*2^(4*#MA*kA+4*#MB*kB)*2^(kA*kB+k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)):=by
 intro MA hMA MB hMB;have hi:=(J hMA).2;have hj:=(J hMB).2;let le:=(wu λ_ : {u:Fin n // u∈ZA}=>(O B)).filter λf =>
  ∀p∈MA,∀(lb:p.1∈ZA) (lc:p.2∈ZA),(ae p=⟨0,by omega⟩->f ⟨p.1,lb⟩⊆f ⟨p.2,lc⟩)/\(ae p=⟨1,by omega⟩->f ⟨p.2,lc⟩⊆f ⟨p.1,lb⟩)/\(ae p=⟨2,by omega⟩->Disjoint (f ⟨p.1,lb⟩) (f ⟨p.2,lc⟩))
 let l3:=(wu λ_ : {u:Fin n // u∈ZB}=>(O (A∪C))).filter λf =>
  ∀p∈MB,∀(lb:p.1∈ZB) (lc:p.2∈ZB),(lw p=⟨0,by omega⟩->f ⟨p.1,lb⟩⊆f ⟨p.2,lc⟩)/\(lw p=⟨1,by omega⟩->f ⟨p.2,lc⟩⊆f ⟨p.1,lb⟩)/\(lw p=⟨2,by omega⟩->Disjoint (f ⟨p.1,lb⟩) (f ⟨p.2,lc⟩))
 let ll:=wu λ_ : {u:Fin n // u∈ZA} =>
  (yo:Finset Bool)×ˢO hl×ˢO hn
 let lm:=wu λ_ : {u:Fin n // u∈ZB}=>(O hm);let af:=(q3×ˢO A×ˢO B×ˢO C).filter λh6 =>
  b6 A B C U W hl hm hn h6
 let hk:=wu λ_ : {u:Fin n // u∈L}=>af;let VA:=MA.image Prod.fst∪MA.image Prod.snd;let VB:=MB.image Prod.fst∪MB.image Prod.snd;let EA:=(VA×ˢZA)∪(ZA×ˢVA);let EB:=(VB×ˢZB)∪(ZB×ˢVB);let E0:=(L×ˢZ)∪(Z×ˢL);let aa:Finset ({e:Fin n × Fin n // e∈EA}->Bool):=yo;let ab:Finset ({e:Fin n × Fin n // e∈EB}->Bool):=yo;let ln:Finset ({e:Fin n × Fin n // e∈ZA×ˢZB}->Bool):=yo;let ac:Finset ({e:Fin n × Fin n // e∈E0}->Bool):=yo;let φ (P:Rel n):=
  ((λu : {u:Fin n // u∈ZA}=>(gv P A B C u.1).2.2.1,λu : {u:Fin n // u∈ZB}=>(gv P A B C u.1).2.1∪(C\(gv P A B C u.1).2.2.2)),((λu : {u:Fin n // u∈ZA} =>
   if u.1∈F then (decide ((gv P A B C u.1).1.val=0),(gv P A B C u.1).2.1,C\(gv P A B C u.1).2.2.2)
   else (decide ((gv P A B C u.1).1.val=1),A\(gv P A B C u.1).2.1,(gv P A B C u.1).2.2.2),
   λu : {u:Fin n // u∈ZB}=>(gv P A B C u.1).2.2.1),
   (λu : {u:Fin n // u∈L}=>gv P A B C u.1,((λe : {e:Fin n × Fin n // e∈EA}=>P e.1.1 e.1.2,λe : {e:Fin n × Fin n // e∈EB}=>P e.1.1 e.1.2),(λe : {e:Fin n × Fin n // e∈ZA×ˢZB}=>if e.1.1∈F then P e.1.1 e.1.2 else P e.1.2 e.1.1,λe : {e:Fin n × Fin n // e∈E0}=>P e.1.1 e.1.2)))))
 let ag:=(le×ˢl3)×ˢ((ll×ˢlm)×ˢ(hk×ˢ((aa×ˢab)×ˢ(ln×ˢac))));have h81:∀P∈ld MA MB,φ P∈ag:=by
  intro P hP;obtain⟨hPos,h26,_,h27,_⟩:=J hP;obtain⟨_,N,h25,h60,h61,_,⟨hZ0,l6,l7,l8,ho⟩⟩:=J hPos;have lf:∀z∈Z,gu A B C U W (gv P A B C z):=λz hz=>by
   rw[←h60,←h61];exact gw N h25 hz
  have h45:∀u∈ZA,u∈Z:=λu j=>yc (yb j);have h46:∀u∈ZB,u∈Z:=λu j=>yc (yc j);have h47:∀u∈L,u∈Z:=λu j=>yb j;have lz:∀u∈F,(gv P A B C u).2.2.1=B.filter (λy=>P u y=true):=by
   intro u j;have ht:=(l6 u j).2.1;dsimp only[gv] at ht ⊢;split_ifs at ht ⊢ with c0 c1 c2
   . rfl
   . rcases ht with h|h<;>cases h
   . rcases ht with h|h<;>cases h
   . rfl
  have a0:∀u∈K,(gv P A B C u).2.2.1=B.filter (λy=>P y u=true):=by
   intro u j;have ht:=(l7 u j).2.1;dsimp only[gv] at ht ⊢;split_ifs at ht ⊢ with c0 c1 c2
   . rcases ht with h|h<;>cases h
   . rfl
   . rfl
   . rcases ht with h|h<;>cases h
  have ao:∀u∈ZB,(gv P A B C u).2.1=A.filter (λa=>P a u=true)/\(gv P A B C u).2.2.2=C.filter (λc=>P u c=true):=by
   intro u j;have ht:(gv P A B C u).1.val=2\/(gv P A B C u).1.val=3:=(qc j).elim (λh=>yh (l8 u h).1) (λh=>yi (ho u h).1);dsimp only[gv] at ht ⊢;split_ifs at ht ⊢ with c0 c1 c2
   . rcases ht with h|h<;>cases h
   . rcases ht with h|h<;>cases h
   . exact⟨rfl,rfl⟩
   . exact⟨rfl,rfl⟩
  refine q7 ⟨q7 ⟨?_,?_⟩,q7 ⟨q7 ⟨?_,?_⟩,q7 ⟨?_,q7 ⟨q7 ⟨ya,ya⟩,q7 ⟨ya,ya⟩⟩⟩⟩⟩
  ·
   refine Q ⟨wv.mpr λ⟨u,j⟩=>
    q9 (lf u (h45 u j)).2.1,?_⟩
   intro p d lb lc;have l4:=h26 p d;dsimp only[ae];split_ifs with h11 h22
   . refine⟨λh=>by injection h with h';omega,λ_=>?_,λh=>by injection h with h';omega⟩
     have ap:P p.1 p.2=true:=by
      rcases l4 with ⟨_,_,h⟩|⟨S,_,_⟩|⟨_,S,_⟩
      . exact h
      . exact yj h11.1 (zp.mp h9 S)
      . exact yj h11.2 (zp.mp h9 S)
     dsimp only[φ];rw[lz p.1 h11.1,lz p.2 h11.2];intro y hy;obtain⟨I,hp2y⟩:=J hy;exact Q ⟨I,N.1.2 p.1 p.2 y ap hp2y⟩
   . refine⟨λ_=>?_,λh=>by injection h with h';omega,λh=>by injection h with h';omega⟩
     have ap:P p.1 p.2=true:=by
      rcases l4 with ⟨R,_,_⟩|⟨_,_,h⟩|⟨R,_,_⟩
      . exact yj h22.1 (qv.mp h9 R)
      . exact h
      . exact yj h22.1 (qv.mp h9 R)
     dsimp only[φ];rw[a0 p.1 h22.1,a0 p.2 h22.2];intro y hy;obtain⟨I,hyp1⟩:=J hy;exact Q ⟨I,N.1.2 y p.1 p.2 hyp1 ap⟩
   . refine⟨λh=>by injection h with h';omega,λh=>by injection h with h';omega,λ_=>?_⟩
     have h12:p.1∈F/\p.2∈K/\P p.1 p.2=false:=by
      rcases l4 with h|h|h
      . exact yj ⟨h.1,h.2.1⟩ h11
      . exact yj ⟨h.1,h.2.1⟩ h22
      . exact h
     dsimp only[φ];rw[lz p.1 h12.1,a0 p.2 h12.2.1,qv];intro y lt a6;have h49:=N.1.2 p.1 y p.2 (J lt).2 (J a6).2;rw[h12.2.2] at h49;exact y5 h49
  ·
   refine Q ⟨wv.mpr λ⟨u,j⟩=>q9
    (wo ((lf u (h46 u j)).1.trans wm)
     (w3.trans wn)),?_⟩
   intro p d lb lc;refine⟨λ_=>?_,λh=>by dsimp only[lw] at h;injection h with h';omega,λh=>by dsimp only[lw] at h;injection h with h';omega⟩
   have ap:P p.1 p.2=true:=h27 p d;have R:=ao p.1 lb;have S:=ao p.2 lc;dsimp only[φ];rw[R.1,R.2,S.1,S.2];intro x hx;rcases qc hx with hh|a7
   . obtain⟨hxA',hxp1⟩:=J hh;exact yb (Q ⟨hxA',N.1.2 x p.1 p.2 hxp1 ap⟩)
   . obtain⟨h65,h83⟩:=qa a7;refine yc (qb ⟨h65,λE=>h83 ?_⟩);exact Q ⟨h65,N.1.2 p.1 p.2 x ap (J E).2⟩
  ·
   rw[wv];intro⟨u,j⟩;dsimp only[φ];by_cases b2:u∈F
   . simp only[b2,↓reduceIte];exact q7 ⟨ya,q7
      ⟨q9 (l6 u b2).2.2.1,q9 (l6 u b2).2.2.2⟩⟩
   . simp only[b2,↓reduceIte];have hu2:u∈K:=(qc j).elim (λh=>yj h b2) id;exact q7 ⟨ya,q7
      ⟨q9 (l7 u hu2).2.2.1,q9 (l7 u hu2).2.2.2⟩⟩
  ·
   rw[wv];intro⟨u,j⟩;exact q9 ((qc j).elim (λh=>(l8 u h).2) (λh=>(ho u h).2))
  ·
   rw[wv];intro⟨u,j⟩;have h18:=lf u (h47 u j);exact Q ⟨q7 ⟨ya,q7 ⟨q9 h18.1,q7 ⟨q9 h18.2.1,q9 h18.2.2.1⟩⟩⟩,hZ0 u j⟩
 have h95:Set.InjOn φ ↑(ld MA MB):=by
  intro q h₁ r h₂ D;obtain⟨h32,_,h37,_,h38⟩:=J h₁;obtain⟨h33,_,h39,_,h40⟩:=J h₂;obtain⟨_,lh,lu,h84,h85,h86,⟨_,h66,h67,h68,h69⟩⟩:=J h32;obtain⟨_,li,ad,h87,h88,h89,⟨_,h70,h71,h72,h73⟩⟩:=J h33;have hf1:=ak q h32;have hf2:=ak r h33;simp only[φ,yx] at D;obtain⟨⟨heB,heAC⟩,⟨⟨h90,h91⟩,⟨heG0,⟨⟨heEA,heEB⟩,⟨h34,heE0⟩⟩⟩⟩⟩:=D;have h35:∀z∈Z,gv q A B C z=gv r A B C z:=by
   intro z hz;rcases qc hz with hz0|hzAB
   . exact yl heG0 ⟨z,hz0⟩
   . rcases qc hzAB with hzA|hzB
     . have hSB:=yl heB ⟨z,hzA⟩;have hR:=yl h90 ⟨z,hzA⟩;have Y:=gw lh lu hz;have T:=gw li ad hz;by_cases a4:z∈F
       . simp only[a4,↓reduceIte,yx] at hR;obtain⟨lv,hSA,hCS⟩:=hR;have b3:(gv q A B C z).1=(gv r A B C z).1:=by
          have a1:=(h66 z a4).2.1;have a2:=(h70 z a4).2.1
          ext;rcases a1 with h|h<;>rcases a2 with h'|h'
          . rw[h,h']
          . rw[h,h'] at lv;norm_num at lv
          . rw[h,h'] at lv;norm_num at lv
          . rw[h,h']
         have b4:(gv q A B C z).2.2.2=(gv r A B C z).2.2.2:=by have R:(gv q A B C z).2.2.2⊆C:=Y.2.2.1;have S:(gv r A B C z).2.2.2⊆C:=T.2.2.1;rw[←Finset.sdiff_sdiff_eq_self R,←Finset.sdiff_sdiff_eq_self S,hCS]
         ext1;· exact b3
         . ext1;· exact hSA
           . ext1;· exact hSB
             . exact b4
       . have be:z∈K:=(qc hzA).elim (λh=>yj h a4) id;simp only[a4,↓reduceIte,yx] at hR;obtain⟨lv,hAS,b4⟩:=hR;have b3:(gv q A B C z).1=(gv r A B C z).1:=by
          have a1:=(h67 z be).2.1;have a2:=(h71 z be).2.1
          ext;rcases a1 with h|h<;>rcases a2 with h'|h'
          . rw[h,h']
          . rw[h,h'] at lv;norm_num at lv
          . rw[h,h'] at lv;norm_num at lv
          . rw[h,h']
         have hSA:(gv q A B C z).2.1=(gv r A B C z).2.1:=by have R:(gv q A B C z).2.1⊆A:=Y.1;have S:(gv r A B C z).2.1⊆A:=T.1;rw[←Finset.sdiff_sdiff_eq_self R,←Finset.sdiff_sdiff_eq_self S,hAS]
         ext1;· exact b3
         . ext1;· exact hSA
           . ext1;· exact hSB
             . exact b4
     . have h52:=yl heAC ⟨z,hzB⟩;have hSB:=yl h91 ⟨z,hzB⟩;have Y:=gw lh lu hz;have T:=gw li ad hz;have b3:(gv q A B C z).1=(gv r A B C z).1:=by
        rcases qc hzB with a4|be
        . ext;rw[(h68 z a4).1,(h72 z a4).1]
        . ext;rw[(h69 z be).1,(h73 z be).1]
       have hSA:(gv q A B C z).2.1=(gv r A B C z).2.1:=by ext a;have ha:=yw.mp h52 a;simp only[wf,wd] at ha;exact⟨λh=>(ha.mp (yh h)).elim id (λhc=>yj hc.1 (qv.mp b1 (Y.1 h))),λh=>(ha.mpr (yh h)).elim id (λhc=>yj hc.1 (qv.mp b1 (T.1 h)))⟩
       have b4:(gv q A B C z).2.2.2=(gv r A B C z).2.2.2:=by
        ext c;have hc:=yw.mp h52 c;simp only[wf,wd] at hc;constructor<;>intro h
        . by_contra hnt;rcases hc.mpr (yi ⟨Y.2.2.1 h,hnt⟩) with hA|hC
          . exact qv.mp b1 (Y.1 hA) (Y.2.2.1 h)
          . exact hC.2 h
        . by_contra hnt;rcases hc.mp (yi ⟨T.2.2.1 h,hnt⟩) with hA|hC
          . exact qv.mp b1 (T.1 hA) (T.2.2.1 h)
          . exact hC.2 h
       ext1;· exact b3
       . ext1;· exact hSA
         . ext1;· exact hSB
           . exact b4
  have h20:Z=(A∪B∪C)ᶜ:=lu.2.1;have hd:=lu.1;have he:=ad.1;have h13:∀z∈Z,∀w∈A∪B∪C,q z w=r z w/\q w z=r w z:=λz hz=>b9 lh li lu ad hz (h35 z hz)
  funext x y
  by_cases aq:x∈Z
  . by_cases l9:y∈Z
    . by_cases hxy:x=y
      . subst hxy;rw[lh.1.1 x,li.1.1 x]
      . by_cases h0:x∈L\/y∈L
        . have E:(x,y)∈E0:=h0.elim
           (λh=>yb (q7 ⟨h,l9⟩))
           (λh=>yc (q7 ⟨aq,h⟩))
          exact yl heE0 ⟨(x,y),E⟩
        . have h21:x∈ZA∪ZB:=(qc aq).elim (λh=>yj (yh h) h0) id;have lg:y∈ZA∪ZB:=(qc l9).elim (λh=>yj (yi h) h0) id;rcases qc h21 with hh|l0<;>rcases qc lg with h5|I
          ·
           by_cases hV:x∈VA\/y∈VA
           . have E:(x,y)∈EA:=hV.elim
              (λh=>yb (q7 ⟨h,h5⟩))
              (λh=>yc (q7 ⟨hh,h⟩))
             exact yl heEA ⟨(x,y),E⟩
           ·
             have hf:¬lj q x y:=λl4=>by
              rcases h37 x hh y h5 hxy l4 with ⟨p,d,rfl|rfl⟩|⟨p,d,rfl|rfl⟩
              . exact hV (yh (yb (ze Prod.fst d)))
              . exact hV (yh (yc (ze Prod.snd d)))
              . exact hV (yi (yb (ze Prod.fst d)))
              . exact hV (yi (yc (ze Prod.snd d)))
             have hg:¬lj r x y:=λl4=>by
              rcases h39 x hh y h5 hxy l4 with ⟨p,d,rfl|rfl⟩|⟨p,d,rfl|rfl⟩
              . exact hV (yh (yb (ze Prod.fst d)))
              . exact hV (yh (yc (ze Prod.snd d)))
              . exact hV (yi (yb (ze Prod.fst d)))
              . exact hV (yi (yc (ze Prod.snd d)))
             rcases qc hh with ar|aj<;>rcases qc h5 with lt|a6
             . rw[y6.mpr λh=>hf (yh ⟨ar,lt,h⟩),
                y6.mpr λh=>hg (yh ⟨ar,lt,h⟩)]
             . cases h1':q x y<;>cases h2':r x y
               . rfl
               . exact yj (yi (yi ⟨ar,a6,h1'⟩)) hf
               . exact yj (yi (yi ⟨ar,a6,h2'⟩)) hg
               . rfl
             . rw[hf1.1 x aj y lt,hf2.1 x aj y lt]
             . rw[y6.mpr λh=>hf (yi (yh ⟨aj,a6,h⟩)),
                y6.mpr λh=>hg (yi (yh ⟨aj,a6,h⟩))]
          ·
           rcases qc hh with ar|aj
           . have h:=yl h34 ⟨(x,y),q7 ⟨hh,I⟩⟩;simp only[ar,↓reduceIte] at h;exact h
           . rw[hf1.2.2.2 x aj y I,hf2.2.2.2 x aj y I]
          ·
           rcases qc h5 with lt|a6
           . rw[hf1.2.2.1 y lt x l0,hf2.2.2.1 y lt x l0]
           . have h96:y∉F:=zp.mp h9 a6;have h:=yl h34 ⟨(y,x),q7 ⟨h5,l0⟩⟩;simp only[h96,↓reduceIte] at h;exact h
          ·
           by_cases hV:x∈VB\/y∈VB
           . have E:(x,y)∈EB:=hV.elim
              (λh=>yb (q7 ⟨h,I⟩))
              (λh=>yc (q7 ⟨l0,h⟩))
             exact yl heEB ⟨(x,y),E⟩
           . have hf:q x y=false:=y6.mpr λl4=>by
              rcases h38 x l0 y I hxy l4 with ⟨p,d,rfl|rfl⟩|⟨p,d,rfl|rfl⟩
              . exact hV (yh (yb (ze Prod.fst d)))
              . exact hV (yh (yc (ze Prod.snd d)))
              . exact hV (yi (yb (ze Prod.fst d)))
              . exact hV (yi (yc (ze Prod.snd d)))
             have hg:r x y=false:=y6.mpr λl4=>by
              rcases h40 x l0 y I hxy l4 with ⟨p,d,rfl|rfl⟩|⟨p,d,rfl|rfl⟩
              . exact hV (yh (yb (ze Prod.fst d)))
              . exact hV (yh (yc (ze Prod.snd d)))
              . exact hV (yi (yb (ze Prod.fst d)))
              . exact hV (yi (yc (ze Prod.snd d)))
             rw[hf,hg]
    . have lp:y∈A∪B∪C:=by rw[h20,qx] at l9;push Not at l9;exact l9
      exact (h13 x aq y lp).1
  . have h31:x∈A∪B∪C:=by rw[h20,qx] at aq;push Not at aq;exact aq
    by_cases l9:y∈Z
    . exact (h13 y l9 x h31).2
    . have lp:y∈A∪B∪C:=by rw[h20,qx] at l9;push Not at l9;exact l9
      rcases qc h31 with h21|a7
      . rcases qc h21 with hh|l0
        . rcases qc lp with lg|as
          . rcases qc lg with h5|I
            . by_cases D:x=y
              . subst D;rw[lh.1.1 x,li.1.1 x]
              . rw[y6.mpr λh=>D (hd.2.2.2.1 x hh y h5 h),
                 y6.mpr λh=>D (he.2.2.2.1 x hh y h5 h)]
            . have E:(x,y)∈g1 q A B<->(x,y)∈g1 r A B:=by rw[h84,h87]
              simp only[g1,wa,wb,hh,I,z5] at E;exact z6.mpr E
          . have E:(x,y)∈g3 q A C<->(x,y)∈g3 r A C:=by rw[h86,h89]
            simp only[g3,wa,wb,hh,as,z5] at E;cases h1':q x y<;>cases h2':r x y
            . rfl
            . exfalso;rw[h1',h2'] at E;exact y5 (E.mp rfl).symm
            . exfalso;rw[h1',h2'] at E;exact y5 (E.mpr rfl).symm
            . rfl
        . rcases qc lp with lg|as
          . rcases qc lg with h5|I
            . rw[hd.2.2.2.2.2.2.1 x l0 y h5,he.2.2.2.2.2.2.1 x l0 y h5]
            . by_cases D:x=y
              . subst D;rw[lh.1.1 x,li.1.1 x]
              . rw[y6.mpr λh=>D (hd.2.2.2.2.1 x l0 y I h),
                 y6.mpr λh=>D (he.2.2.2.2.1 x l0 y I h)]
          . have E:(x,y)∈g2 q B C<->(x,y)∈g2 r B C:=by rw[h85,h88]
            simp only[g2,wa,wb,l0,as,z5] at E;exact z6.mpr E
      . rcases qc lp with lg|as
        . rcases qc lg with h5|I
          . rw[hd.2.2.2.2.2.2.2.2 x a7 y h5,he.2.2.2.2.2.2.2.2 x a7 y h5]
          . rw[hd.2.2.2.2.2.2.2.1 x a7 y I,he.2.2.2.2.2.2.2.1 x a7 y I]
        . by_cases D:x=y
          . subst D;rw[lh.1.1 x,li.1.1 x]
          . rw[y6.mpr λh=>D (hd.2.2.2.2.2.1 x a7 y as h),
             y6.mpr λh=>D (he.2.2.2.2.2.1 x a7 y as h)]
 have h123:#le<=3^(#MA*#B)*2^((kA-2*#MA)*#B):=os ZA B MA hi ae;have h116:#l3<=3^(#MB*(#A+#C))*2^((kB-2*#MB)*(#A+#C)):=by have R:=os ZB (A∪C) MB hj lw;rw[qs b1] at R;exact R
 have h117:#ll<=2^(kA*(t+1)):=by
  dsimp only[ll];rw[ww,prod_const,wq,zl,qn,qn,wq,jo,qo,qo]
  calc (2*(2^#hl*2^#hn))^kA=(2^(#hl+#hn+1))^kA:=by rw[yf,yf,pow_one];ring
   _=2^(kA*(#hl+#hn+1)):=by rw[←yg,z3 kA]
   _<=2^(kA*(t+1)):=y8 (wy kA (by omega))
 have h118:#lm<=2^(kB*(t+1)):=by dsimp only[lm];rw[ww,prod_const,wq,zl,qo,←yg,z3 #hm kB];exact y8 (wy kB (by omega))
 have h124:#hk<=2^(k0*(484*n/1000)):=by
  dsimp only[hk];rw[ww,prod_const,wq,zl]
  calc #af^k0<=(2^(484*n/1000))^k0:=y1 (b8 hn7 h76 h77 hBl hBu h43 h44 h94) k0
   _=2^(k0*(484*n/1000)):=by rw[←yg,z3]
 have h54:#EA<=4*#MA*kA:=by
  have hVA:#VA<=2*#MA:=(qr _ _).trans
   (by have R:#(MA.image Prod.fst)<=#MA:=j7
       have S:#(MA.image Prod.snd)<=#MA:=j7;omega)
  calc #EA<=#(VA×ˢZA)+#(ZA×ˢVA):=qr _ _
   _=#VA*kA+kA*#VA:=by rw[qn,qn]
   _<=(2*#MA)*kA+kA*(2*#MA):=by gcongr
   _=4*#MA*kA:=by ring
 have h55:#EB<=4*#MB*kB:=by
  have hVB:#VB<=2*#MB:=(qr _ _).trans
   (by have R:#(MB.image Prod.fst)<=#MB:=j7
       have S:#(MB.image Prod.snd)<=#MB:=j7;omega)
  calc #EB<=#(VB×ˢZB)+#(ZB×ˢVB):=qr _ _
   _=#VB*kB+kB*#VB:=by rw[qn,qn]
   _<=(2*#MB)*kB+kB*(2*#MB):=by gcongr
   _=4*#MB*kB:=by ring
 have h56:#E0<=2*k0*k:=by
  calc #E0<=#(L×ˢZ)+#(Z×ˢL):=qr _ _
   _=k0*k+k*k0:=by rw[qn,qn]
   _=2*k0*k:=by ring
 have h125:#aa<=2^(4*#MA*kA):=by simp only[aa,wq,jn,jo,zl];exact y8 h54
 have h126:#ab<=2^(4*#MB*kB):=by simp only[ab,wq,jn,jo,zl];exact y8 h55
 have h36:#ln=2^(kA*kB):=by simp only[ln,wq,jn,jo,zl,qn];rfl
 have h127:#ac<=2^(2*k0*k):=by simp only[ac,wq,jn,jo,zl];exact y8 h56
 calc #(ld MA MB)<=#ag:=qy φ h81 h95
  _=(#le*#l3)*((#ll*#lm)*(#hk*((#aa*#ab)*(#ln*#ac)))):=by simp only[ag,qn]
  _<=(3^(#MA*#B)*2^((kA-2*#MA)*#B)*(3^(#MB*(#A+#C))*2^((kB-2*#MB)*(#A+#C))))*((2^(kA*(t+1))*2^(kB*(t+1)))*(2^(k0*(484*n/1000))*((2^(4*#MA*kA)*2^(4*#MB*kB))*(2^(kA*kB)*2^(2*k0*k))))):=by rw[h36];gcongr
  _=3^(#MA*#B)*2^((kA-2*#MA)*#B)*(3^(#MB*(#A+#C))*2^((kB-2*#MB)*(#A+#C)))*2^(4*#MA*kA+4*#MB*kB)*2^(kA*kB+k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)):=by rw[add_mul kA kB (t+1)];simp only[yf];ring
have la:=@gh n;have a5:∀(u m V:ℕ),2*m<=u->u<=n/100000->489*n/1000<=V->(n^2)^m*(3^(m*V)*2^((u-2*m)*V))*2^(4*m*u)<=2^(u*V):=by
 intro u m V h2m j hV;have h57:n+1<=2^(n/1000):=gr (ym (by norm_num) hn7);have h119:n^2<=2^(2*(n/1000)):=by
  calc n^2<=(n+1)^2:=y1 (y4 n) 2
   _<=(2^(n/1000))^2:=y1 h57 2
   _=2^(2*(n/1000)):=by rw[←yg,z3]
 have h97:m*(2*(n/1000))+4*m*u<=m*V/3:=by
  have R:2*(n/1000)+4*u<=V/4:=by omega
  have S:m*(2*(n/1000)+4*u)<=m*(V/4):=wy m R;have h3:m*(V/4)<=m*V/3:=by
   have ha:(V/4)*4<=V:=y2 V 4;have hb:m*V < (m*V/3+1)*3:=by omega
   have hc:m*(V/4)*4<=m*V:=by
    calc m*(V/4)*4=m*((V/4)*4):=by ring
     _<=m*V:=wy m ha
   rcases eq_or_ne m 0 with rfl|hm0
   . simp
   . nlinarith only[hc,hb,hV,hm0,hn7]
  linarith only[S,h3]
 have h99:4^(m*V)=2^(2*m*V):=by rw[show 4=2^2 by norm_num,←yg];congr 1;ring
 have h23:2*m*V+(u-2*m)*V=u*V:=by rw[←add_mul,Nat.add_sub_of_le h2m]
 calc (n^2)^m*(3^(m*V)*2^((u-2*m)*V))*2^(4*m*u)<=(2^(2*(n/1000)))^m*(3^(m*V)*2^((u-2*m)*V))*2^(4*m*u):=by gcongr
  _=(3^(m*V)*2^(m*(2*(n/1000))+4*m*u))*2^((u-2*m)*V):=by rw[←yg,z3 (2*(n/1000)) m,yf];ring
  _<=(3^(m*V)*2^(m*V/3))*2^((u-2*m)*V):=yd (ye (y8 h97))
  _<=4^(m*V)*2^((u-2*m)*V):=yd (rl (m*V))
  _=2^(2*m*V+(u-2*m)*V):=by rw[h99,←yf]
  _=2^(u*V):=by rw[h23]
have h58:kA<=n/100000:=(qk (wm.trans wn)).trans h28;have h59:kB<=n/100000:=(qk (wn.trans wn)).trans h28;have lq:=@gg n;let o:=2^(kA*kB+k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1));have h24:∑p∈G×ˢH,#(ld p.1 p.2)<=(n+1)^2*2^(kA*#B+kB*(#A+#C))*o:=by
 rw[←qz (g:=λp=>(#(p.1),#(p.2)))
  (t:=yp (n+1)×ˢyp (n+1))]
 . calc _<=∑_mm∈yp (n+1)×ˢyp (n+1),
         2^(kA*#B+kB*(#A+#C))*o:=by
         apply qm;intro⟨mA,mB⟩ _;by_cases ah:2*mA<=kA/\2*mB<=kB
         . have h16:#((G×ˢH).filter λp=>(#(p.1),#(p.2))=(mA,mB))<=
            (n^2)^mA*(n^2)^mB:=by
            have hsub:((G×ˢH).filter λp=>(#(p.1),#(p.2))=(mA,mB))⊆(G.filter λM=>#M=mA)×ˢ(H.filter λM=>#M=mB):=by intro⟨MA,MB⟩ d;obtain⟨hP,D⟩:=J d;simp only[yx] at D;exact q7 ⟨Q ⟨(q6 hP).1,D.1⟩,Q ⟨(q6 hP).2,D.2⟩⟩
            exact (qk hsub).trans (by
             rw[qn];exact wz (la ZA mA) (la ZB mB))
           calc _<=∑_p∈(G×ˢH).filter (λp=>(#(p.1),#(p.2))=(mA,mB)),(3^(mA*#B)*2^((kA-2*mA)*#B)*(3^(mB*(#A+#C))*2^((kB-2*mB)*(#A+#C)))*2^(4*mA*kA+4*mB*kB)*o):=by apply qm;intro⟨MA,MB⟩ d;obtain⟨hP,D⟩:=J d;simp only[yx] at D;rw[←D.1,←D.2];exact aw MA (q6 hP).1 MB (q6 hP).2
            _=#((G×ˢH).filter λp=>(#(p.1),#(p.2))=(mA,mB))*(3^(mA*#B)*2^((kA-2*mA)*#B)*(3^(mB*(#A+#C))*2^((kB-2*mB)*(#A+#C)))*2^(4*mA*kA+4*mB*kB)*o):=by rw[qp,y7]
            _<=((n^2)^mA*(n^2)^mB)*(3^(mA*#B)*2^((kA-2*mA)*#B)*(3^(mB*(#A+#C))*2^((kB-2*mB)*(#A+#C)))*(2^(4*mA*kA)*2^(4*mB*kB))*o):=by rw[yf];exact yd h16
            _=((n^2)^mA*(3^(mA*#B)*2^((kA-2*mA)*#B))*2^(4*mA*kA))*((n^2)^mB*(3^(mB*(#A+#C))*2^((kB-2*mB)*(#A+#C)))*2^(4*mB*kB))*o:=by ring
            _<=2^(kA*#B)*2^(kB*(#A+#C))*o:=yd (wz
             (a5 kA mA #B ah.1 h58 (by omega))
             (a5 kB mB (#A+#C) ah.2 h59 h42))
            _=2^(kA*#B+kB*(#A+#C))*o:=by rw[←yf]
         . have hem:(G×ˢH).filter (λp=>(#(p.1),#(p.2))=(mA,mB))=∅:=by
            rw[zf];intro⟨MA,MB⟩ d;obtain⟨hP,D⟩:=J d;simp only[yx] at D;have R:=lq ZA MA (J (q6 hP).1).2;have S:=lq ZB MB (J (q6 hP).2).2;exact ah ⟨D.1 ▸ R,D.2 ▸ S⟩
           rw[hem,jx];exact zo _
    _=(n+1)^2*2^(kA*#B+kB*(#A+#C))*o:=by rw[qp,qn,wr,y7,←sq];ring
 . intro⟨MA,MB⟩ d;have R:=lq ZA MA (J (q6 d).1).2;have S:=lq ZB MB (J (q6 d).2).2;dsimp only;exact q7 ⟨w7.mpr (by dsimp only[ZA] at R;omega),w7.mpr (by dsimp only[ZB] at S;omega)⟩
calc #Pos<=∑p∈G×ˢH,#(ld p.1 p.2):=(qk h78).trans qq
 _<=(n+1)^2*2^(kA*#B+kB*(#A+#C))*o:=h24
 _=(n+1)^2*2^(kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)):=by dsimp only[o];rw[z4,←yf];congr 2;ring}
lemma bc {n:ℕ} (i:3*10^6<=n): n+1<=2^(n/100000):=by{
have d:∀m:ℕ,25<=m->100000*(m+1)<=2^m:=by
 intro m g;induction m,g using Nat.le_induction with
 |base=>norm_num
 |succ k hk ih =>
  rw[pow_succ'];omega
have e:25<=n/100000:=by omega
have f:n+1<=100000*(n/100000+1):=by omega
exact f.trans (d (n/100000) e)}
open Classical in
lemma bd {n:ℕ} (hk:10^10<=n) (hl:∀(A C:l n) (b:ℕ),#A<=435*n/1000->#C<=435*n/1000->48*n/100<=b->b<=n->∑M∈(O (A×ˢC)).erase ∅,(vk A C M)^b <=2^(b*(#A+#C)- n/100)) {d A B C q r v x z:l n} (aw:49*n/100<=#d) (ax:#d<=52*n/100) (h7:#A<=435*n/1000) (h8:#C<=435*n/1000) (hv:49*n/100<=#B) (a9:#B<=51*n/100) (aa:1<=#(q∪((r∪v)∪(x∪z)))) (l6:#(q∪((r∪v)∪(x∪z)))<=n/100000) (a0:#d=#B+#(x∪z)) (ln:n-#d=#A+#C+#(r∪v)+#q) (l1:Disjoint r v) (l2:Disjoint x z) (G:Disjoint (r∪v) (x∪z)) (h0:Disjoint q ((r∪v)∪(x∪z))) (ly:Disjoint A C):
 let Z:=q∪((r∪v)∪(x∪z))
 let s:=4*n/1000;
 #((q1 n).filter λP =>
  let D:=g1 P A B;let E:=g2 P B C
  let h9:=gj A B D;let hd:=gl A B C D E;let he:=gk B C E
  q4 P/\vf P A B C Z/\
  ¬g9 A B C D E s/\
  #h9+#hd+#he < 3*n/1000/\
  ba P A B C q r v x z D E)*
  ((n+1)*2^(n/10000)*2^(77*n/100000+76))<=
  2^(#d*(n-#d)):=by{
classical
intro Z s;have ab:10^7<=n:=ym (by norm_num) hk;have l7:10^6<=n:=ym (by norm_num) hk;have ac:n+1<=2^(n/100000):=bc (ym (by norm_num) hk);let i (X:l n):=(O X).filter λT=>#T<=n/100000;have p:∀X:l n,#(i X)<=2^(19*n/100000+19):=λX =>
 (oo X ((zt X))).trans (ol n)
let ZA:=r∪v;let ZB:=x∪z;let kA:=#ZA;let kB:=#ZB;let k0:=#q;let k:=#Z;let R:=(q1 n).filter λP =>
 let D:=g1 P A B;let E:=g2 P B C;let h9:=gj A B D;let hd:=gl A B C D E;let he:=gk B C E
 q4 P/\vf P A B C Z/\
 ¬g9 A B C D E s/\
 #h9+#hd+#he < 3*n/1000/\
 ba P A B C q r v x z D E
have ay:k=k0+kA+kB:=by dsimp only[k,Z,k0,kA,kB,ZA,ZB];rw[qs h0,qs G];ring
have az:k<=n/100000:=l6;have b0:1<=k:=aa;have hh:489*n/1000<=#A+#C:=by have ad:#d<=n:=(zt d);have o:kA=#(r∪v):=rfl;have H:kB=#(x∪z):=rfl;have K:k0=#q:=rfl;omega
have l8:#A+#C<=n-#B:=by have o:kA=#(r∪v):=rfl;have H:kB=#(x∪z):=rfl;have K:k0=#q:=rfl;omega
have hm:∀P∈R,1<=k0\/1<=#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)):=by
 intro P hP;by_cases hs:1<=k0
 . exact yh hs
 . right
   obtain⟨_,l0,hr,_,_,⟨_,li,lj,lk,ll⟩⟩:=J hP;have ae:(ZA∪ZB).Nonempty:=k1.mp (by
    rw[qs G];change 0 < kA+kB;omega)
   obtain⟨u,hu⟩:=ae;have af:u∈Z:=yc hu;have h4:=vh l0 hr af;rcases qc hu with ak|al
   . rcases qc ak with hi|hj
     . have l4:=(li u hi).2.2.1;have l9:(gv P A B C u).2.1.Nonempty:=by
        have m:=(li u hi).2.1;dsimp only[gv] at m ⊢;split_ifs at m ⊢ with c0 c1 c2
        . obtain⟨a,ha,am⟩:=c0.1;exact⟨a,Q ⟨ha,am⟩⟩
        . rcases m with h|h<;>cases h
        . rcases m with h|h<;>cases h
        . have c3:∃a∈A,P a u=true:=by
           rcases h4 with h|h|h|h
           . exact yj h c0
           . exact yj h c1
           . exact yj h c2
           . exact h.1
          obtain⟨a,ha,an⟩:=c3;exact⟨a,Q ⟨ha,an⟩⟩
       have o:=k1.mpr (l9.mono l4);omega
     . have l5:=(lj u hj).2.2.2;have la:(gv P A B C u).2.2.2.Nonempty:=by
        have m:=(lj u hj).2.1;dsimp only[gv] at m ⊢;split_ifs at m ⊢ with c0 c1 c2
        . rcases m with h|h<;>cases h
        . obtain⟨c,hc,ao⟩:=c1.1;exact⟨c,Q ⟨hc,ao⟩⟩
        . obtain⟨c,hc,ap⟩:=c2.2.1;exact⟨c,Q ⟨hc,ap⟩⟩
        . rcases m with h|h<;>cases h
       have o:=k1.mpr (la.mono l5);omega
   . rcases qc al with hi|hj
     . have L:=(lk u hi).2;have S:(gv P A B C u).2.2.1.Nonempty:=by
        have m:=(lk u hi).1;dsimp only[gv] at m ⊢;by_cases c0:(∃a∈A,P u a=true)/\∀w∈A∪B∪C,P w u=false
        . rw[if_pos c0] at m;simp only at m;omega
        . rw[if_neg c0] at m ⊢;by_cases c1:(∃c∈C,P c u=true)/\∀w∈A∪B∪C,P u w=false
          . rw[if_pos c1] at m;simp only at m;omega
          . rw[if_neg c1] at m ⊢;by_cases c2:(∃b∈B,P b u=true)/\(∃c∈C,P u c=true)/\(∀w∈A∪B,P u w=false)/\(∀c∈C,P c u=false)
            . rw[if_pos c2];obtain⟨y,hy,aq⟩:=c2.1;exact⟨y,Q ⟨hy,aq⟩⟩
            . rw[if_neg c2] at m;simp only at m;omega
       have o:=k1.mpr (S.mono L);omega
     . have L:=(ll u hj).2;have S:(gv P A B C u).2.2.1.Nonempty:=by
        have m:=(ll u hj).1;dsimp only[gv] at m ⊢;by_cases c0:(∃a∈A,P u a=true)/\∀w∈A∪B∪C,P w u=false
        . rw[if_pos c0] at m;simp only at m;omega
        . rw[if_neg c0] at m ⊢;by_cases c1:(∃c∈C,P c u=true)/\∀w∈A∪B∪C,P u w=false
          . rw[if_pos c1] at m;simp only at m;omega
          . rw[if_neg c1] at m ⊢;by_cases c2:(∃b∈B,P b u=true)/\(∃c∈C,P u c=true)/\(∀w∈A∪B,P u w=false)/\(∀c∈C,P c u=false)
            . rw[if_pos c2] at m;simp only at m;omega
            . rw[if_neg c2];have c3:∃y∈B,P u y=true:=by
               rcases h4 with h|h|h|h
               . exact yj h c0
               . exact yj h c1
               . exact yj h c2
               . exact h.2.1
              obtain⟨y,hy,ar⟩:=c3;exact⟨y,Q ⟨hy,ar⟩⟩
       have o:=k1.mpr (S.mono L);omega
let f:=(O A×ˢO B×ˢO C).filter λb =>
 #(b.1)+#(b.2.1)+#(b.2.2)<=n/100000/\(1<=k0\/1<=#(b.1)+#(b.2.1)+#(b.2.2))
let g:=(O A×ˢO B×ˢO C).filter λb =>
 n/100000 < #(b.1)+#(b.2.1)+#(b.2.2)/\#(b.1)+#(b.2.1)+#(b.2.2) < 3*n/1000
let e (b:l n × l n × l n):=
 R.filter λP =>
  gj A B (g1 P A B)=b.1/\
  gl A B C (g1 P A B) (g2 P B C)=b.2.1/\
  gk B C (g2 P B C)=b.2.2
have I:∀b∈O A×ˢO B×ˢO C,
 let t:=#(b.1)+#(b.2.1)+#(b.2.2)
 t < 3*n/1000->
 #(e b)*2^(t*(39*n/10000)+k0*(5*n/1000))<=2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d)):=by
 intro⟨Ab,Bb,Cb⟩ hb t m;have b1:t=#Ab+#Bb+#Cb:=rfl;have ag:Ab⊆A:=q8 (q6 hb).1;have ah:Bb⊆B:=q8 (q6 (q6 hb).2).1;have ai:Cb⊆C:=q8 (q6 (q6 hb).2).2;let j:=((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λtr =>
  tr.2.2⊆vq A B C tr.1 tr.2.1/\¬g9 A B C tr.1 tr.2.1 s/\
  gj A B tr.1=Ab/\gl A B C tr.1 tr.2.1=Bb/\gk B C tr.2.1=Cb
 have hn:#j*2^(t*(4*n/1000))<=2*2^(#B*(#A+#C)):=by
  have hw:3*(4*n/1000)<=12*n/1000:=by omega
  by_cases b2:#Bb<=#Ab/\#Cb<=#Ab
  . have F:j⊆((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λtr =>
     tr.2.2⊆vq A B C tr.1 tr.2.1/\¬g9 A B C tr.1 tr.2.1 s/\Ab⊆gj A B tr.1:=by
     intro tr W;obtain⟨o,H,K,h4,_,_⟩:=J W;exact Q ⟨o,H,K,h4 ▸ j8 _⟩
    have U:t*(4*n/1000)<=#Ab*(12*n/1000):=by
     calc t*(4*n/1000)<=(3*#Ab)*(4*n/1000):=yd (by omega)
      _=#Ab*(3*(4*n/1000)):=by ring
      _<=#Ab*(12*n/1000):=ye hw
    exact (wz (qk F) (y8 U)).trans
     (gm l7 hl ag h7 h8 hv)
  . by_cases b3:#Cb<=#Bb
    . have aj:#Ab<=#Bb:=by omega
      have F:j⊆((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λtr =>
       tr.2.2⊆vq A B C tr.1 tr.2.1/\Bb⊆gl A B C tr.1 tr.2.1:=by
       intro tr W;obtain⟨o,H,_,_,h5,_⟩:=J W;exact Q ⟨o,H,h5 ▸ j8 _⟩
      have U:t*(4*n/1000)<=#Bb*(80*n/1000):=by
       calc t*(4*n/1000)<=(3*#Bb)*(4*n/1000):=yd (by omega)
        _=#Bb*(3*(4*n/1000)):=by ring
        _<=#Bb*(80*n/1000):=ye (by omega)
      exact (wz (qk F) (y8 U)).trans
       (gp l7 hl ly ah (by omega) h7 h8 hv hh)
    . have hx:#Ab<=#Cb/\#Bb<=#Cb:=by omega
      have F:j⊆((O (A×ˢB))×ˢ(O (B×ˢC))×ˢ(O (A×ˢC))).filter λtr =>
       tr.2.2⊆vq A B C tr.1 tr.2.1/\¬g9 A B C tr.1 tr.2.1 s/\Cb⊆gk B C tr.2.1:=by
       intro tr W;obtain⟨o,H,K,_,_,h6⟩:=J W;exact Q ⟨o,H,K,h6 ▸ j8 _⟩
      have U:t*(4*n/1000)<=#Cb*(12*n/1000):=by
       calc t*(4*n/1000)<=(3*#Cb)*(4*n/1000):=yd (by omega)
        _=#Cb*(3*(4*n/1000)):=by ring
        _<=#Cb*(12*n/1000):=ye hw
      exact (wz (qk F) (y8 U)).trans
       (gn l7 hl ai h7 h8 hv)
 have lo:e (Ab,Bb,Cb)⊆j.biUnion λtr =>
  (q1 n).filter λP =>
   q4 P/\vf P A B C Z/\
   g1 P A B=tr.1/\g2 P B C=tr.2.1/\g3 P A C=tr.2.2/\
   ba P A B C q r v x z tr.1 tr.2.1:=by
  intro P hP;obtain⟨as,o,H,K⟩:=J hP;obtain⟨_,l0,hr,lm,_,a7⟩:=J as;refine qh ⟨(g1 P A B,g2 P B C,g3 P A C),?_,?_⟩
  . exact Q ⟨q7 ⟨q9 (y9),
     q7 ⟨q9 (y9),q9 (y9)⟩⟩,
     g4 l0 A B C,lm,o,H,K⟩
  . exact Q ⟨ya,l0,hr,rfl,rfl,rfl,a7⟩
 have ho:#(e (Ab,Bb,Cb))<=#j *((n+1)^2*2^(kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1))):=by
  calc #(e (Ab,Bb,Cb))<=∑tr∈j,#((q1 n).filter λP =>
        q4 P/\vf P A B C Z/\
        g1 P A B=tr.1/\g2 P B C=tr.2.1/\g3 P A C=tr.2.2/\
        ba P A B C q r v x z tr.1 tr.2.1):=
        (qk lo).trans qq
   _<=∑_tr∈j,(n+1)^2*2^(kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)):=by
    apply qm;intro tr W;obtain⟨_,_,a8,o,H,K⟩:=J W;have hfew':#(gj A B tr.1)+#(gl A B C tr.1 tr.2.1)+#(gk B C tr.2.1) < 3*n/1000:=by rw[o,H,K];exact m
    have lp:=bb ab l1 l2 G h0 ly
     h7 h8 hv a9 hh l8 l6 a8 hfew' (M_AC:=tr.2.2)
    refine lp.trans (le_of_eq ?_);dsimp only[kA,kB,k0,k,Z,ZA,ZB,t];rw[o,H,K]
   _=_:=by rw[qp,y7]
 have hf:#B*(#A+#C)+kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)+(t*(39*n/10000)+k0*(5*n/1000))<=t*(4*n/1000)+n/100000+#d*(n-#d):=by
  have lb:#B*(#A+#C)+kA*#B+kB*(#A+#C)+kA*kB+k0*#d =#d*(n-#d):=by dsimp only[kA,kB,k0,ZA,ZB];rw[ln,a0];ring
  have lc:k0*(484*n/1000)+2*k0*k+k0*(5*n/1000)<=k0*#d:=by
   have o:484*n/1000+2*k+5*n/1000<=#d:=by omega
   calc k0*(484*n/1000)+2*k0*k+k0*(5*n/1000)=k0*(484*n/1000+2*k+5*n/1000):=by ring
    _<=k0*#d:=wy k0 o
  have lq:(kA+kB)*(t+1)+t*(39*n/10000)<=t*(4*n/1000)+n/100000:=by
   have o:kA+kB<=n/100000:=by omega
   have H:(kA+kB)*t<=t*(n/100000):=by rw[z3 t];exact wx t o
   have K:n/100000+39*n/10000<=4*n/1000:=by omega
   have h4:t*(n/100000)+t*(39*n/10000)<=t*(4*n/1000):=by rw[←mul_add];exact wy t K
   linarith only[o,H,h4]
  linarith only[lb,lc,lq]
 have V:#(e (Ab,Bb,Cb))*2^(t*(39*n/10000)+k0*(5*n/1000))*2^(t*(4*n/1000))<=2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d))*2^(t*(4*n/1000)):=by
  calc #(e (Ab,Bb,Cb))*2^(t*(39*n/10000)+k0*(5*n/1000))*2^(t*(4*n/1000))<=(#j*2^(t*(4*n/1000)))*((n+1)^2*2^(kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1))*2^(t*(39*n/10000)+k0*(5*n/1000))):=by have o:=wx (2^(t*(39*n/10000)+k0*(5*n/1000))*2^(t*(4*n/1000))) ho;linarith only[o]
   _<=(2*2^(#B*(#A+#C)))*((n+1)^2*2^(kA*#B+kB*(#A+#C)+kA*kB +k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1))*2^(t*(39*n/10000)+k0*(5*n/1000))):=yd hn
   _=2*(n+1)^2*2^(#B*(#A+#C)+kA*#B+kB*(#A+#C)+kA*kB+k0*(484*n/1000)+2*k0*k+(kA+kB)*(t+1)+(t*(39*n/10000)+k0*(5*n/1000))):=by simp only[yf];ring
   _<=2*(n+1)^2*2^(t*(4*n/1000)+n/100000+#d*(n-#d)):=ye (y8 hf)
   _=2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d))*2^(t*(4*n/1000)):=by simp only[yf];ring
 exact zy V (by positivity)
have lr:R⊆f.biUnion e∪g.biUnion e:=by
 intro P hP;obtain⟨_,_,_,_,a1,_⟩:=J hP;let b:=(gj A B (g1 P A B),gl A B C (g1 P A B) (g2 P B C),
  gk B C (g2 P B C))
 have hz:b∈O A×ˢO B×ˢ(O C):=q7 ⟨q9 (y9),q7 ⟨q9 (y9),q9 (y9)⟩⟩;have ld:P∈e b:=Q ⟨hP,rfl,rfl,rfl⟩;by_cases hx:#(b.1)+#(b.2.1)+#(b.2.2)<=n/100000
 . exact yb (qh ⟨b,Q ⟨hz,hx,hm P hP⟩,ld⟩)
 . exact yc (qh ⟨b,Q ⟨hz,by omega,a1⟩,ld⟩)
have a2:#f<=2^(57*n/100000+57):=by
 have F:f⊆i A×ˢi B×ˢi C:=by
  intro b hb;obtain⟨Y,hx,_⟩:=J hb;exact q7 ⟨Q ⟨(q6 Y).1,by omega⟩,q7 ⟨Q ⟨(q6 (q6 Y).2).1,by omega⟩,Q ⟨(q6 (q6 Y).2).2,by omega⟩⟩⟩
 calc #f<=#(i A×ˢi B×ˢi C):=qk F
  _=#(i A)*(#(i B)*#(i C)):=by rw[qn,qn]
  _<=2^(19*n/100000+19)*(2^(19*n/100000+19)*2^(19*n/100000+19)):=wz (p A) (wz (p B) (p C))
  _=2^(3*(19*n/100000+19)):=by simp only[←yf];congr 1;ring
  _<=2^(57*n/100000+57):=y8 (by omega)
have ls:#(f.biUnion e)*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))<=2^(#d*(n-#d)):=by
 have le:∀b∈f,#(e b)*2^(39*n/10000)<=2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d)):=by
  intro b hb;obtain⟨Y,hx,au⟩:=J hb;have lf:#(b.1)+#(b.2.1)+#(b.2.2) < 3*n/1000:=by omega
  have hp:39*n/10000<=(#(b.1)+#(b.2.1)+#(b.2.2))*(39*n/10000)+k0*(5*n/1000):=by
   rcases au with hs|av
   . have o:1*(5*n/1000)<=k0*(5*n/1000):=yd hs;omega
   . have o:1*(39*n/10000)<=(#(b.1)+#(b.2.1)+#(b.2.2))*(39*n/10000):=
      yd av
     omega
  exact (ye (y8 hp)).trans (I b Y lf)
 have lt:57*n/100000+57+2+4*(n/100000)+n/10000+(77*n/100000+76)<=39*n/10000:=by omega
 have V:#(f.biUnion e)*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))*2^(39*n/10000)<=2^(#d*(n-#d))*2^(39*n/10000):=by
  have N:(∑b∈f,#(e b))*2^(39*n/10000)<=#f*(2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d))):=by rw[wi];exact (qm le).trans (by rw[qp,y7])
  calc #(f.biUnion e)*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))*2^(39*n/10000)=(#(f.biUnion e)*2^(39*n/10000))*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76))):=by ring
   _<=(#f*(2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d))))*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76))):=yd ((yd qq).trans N)
   _<=(2^(57*n/100000+57)*(2*(2^(n/100000))^2*2^(n/100000)*2^(#d*(n-#d))))*(2*(2^(n/100000)*2^(n/10000)*2^(77*n/100000+76))):=by gcongr
   _=2^(#d*(n-#d))*2^(57*n/100000+57+2+4*(n/100000)+n/10000+(77*n/100000+76)):=by
    rw[show 4*(n/100000)=n/100000+n/100000+n/100000+n/100000 by ring]
    simp only[yf];ring
   _<=2^(#d*(n-#d))*2^(39*n/10000):=ye (y8 lt)
 exact zy V (by positivity)
have a3:#g<=2^(3*n):=by
 have F:g⊆O A×ˢO B×ˢ(O C):=y9
 calc #g<=2^#A*(2^#B*2^#C):=by
       have:=qk F
       rw[qn,qn,qo,qo,qo] at this;exact this
  _=2^(#A+#B+#C):=by simp only[yf];ring
  _<=2^(3*n):=by have hA:#A<=n:=(zt A);have hB:#B<=n:=(zt B);have hC:#C<=n:=(zt C);exact y8 (by omega)
have lu:#(g.biUnion e)*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))<=2^(#d*(n-#d)):=by
 have lz:10*n<=(n/100000)*(39*n/10000):=by
  have o:10^5<=n/100000:=by omega
  have K:10^5*(39*n/10000)<=(n/100000)*(39*n/10000):=yd o;omega
 have lg:∀b∈g,#(e b)*2^(10*n)<=2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d)):=by
  intro b hb;obtain⟨Y,hgt,lf⟩:=J hb;have hp:10*n<=(#(b.1)+#(b.2.1)+#(b.2.2))*(39*n/10000)+k0*(5*n/1000):=by have o:(n/100000)*(39*n/10000)<=(#(b.1)+#(b.2.1)+#(b.2.2))*(39*n/10000):=yd (by omega);omega
  exact (ye (y8 hp)).trans (I b Y lf)
 have lv:3*n+2+4*(n/100000)+n/10000+(77*n/100000+76)<=10*n:=by omega
 have V:#(g.biUnion e)*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))*2^(10*n)<=2^(#d*(n-#d))*2^(10*n):=by
  have N:(∑b∈g,#(e b))*2^(10*n)<=#g*(2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d))):=by rw[wi];exact (qm lg).trans (by rw[qp,y7])
  calc #(g.biUnion e)*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))*2^(10*n)=(#(g.biUnion e)*2^(10*n))*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76))):=by ring
   _<=(#g*(2*(n+1)^2*2^(n/100000)*2^(#d*(n-#d))))*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76))):=yd ((yd qq).trans N)
   _<=(2^(3*n)*(2*(2^(n/100000))^2*2^(n/100000)*2^(#d*(n-#d))))*(2*(2^(n/100000)*2^(n/10000)*2^(77*n/100000+76))):=by gcongr
   _=2^(#d*(n-#d))*2^(3*n+2+4*(n/100000)+n/10000+(77*n/100000+76)):=by
    rw[show 4*(n/100000)=n/100000+n/100000+n/100000+n/100000 by ring]
    simp only[yf];ring
   _<=2^(#d*(n-#d))*2^(10*n):=ye (y8 lv)
 exact zy V (by positivity)
have hu:=(qk lr).trans (qr _ _);have lh:(#(f.biUnion e)+#(g.biUnion e))*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76)))<=2*2^(#d*(n-#d)):=by rw[add_mul];linarith only[ls,lu]
have lx:2*(#R*((n+1)*2^(n/10000)*2^(77*n/100000+76)))<=2*2^(#d*(n-#d)):=by
 calc _=#R*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76))):=by ring
  _<=(#(f.biUnion e)+#(g.biUnion e))*(2*((n+1)*2^(n/10000)*2^(77*n/100000+76))):=yd hu
  _<=_:=lh
exact Nat.le_of_mul_le_mul_left lx (by norm_num)}
inductive _zS180|mk
open Classical in
lemma bf : ∀ᶠ n:ℕ in Filter.atTop,#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) (4*n/1000)/\#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)) < 3*n/1000)*2^(n/10000)<=
 q5 n:=by{
filter_upwards [Filter.eventually_ge_atTop (10^10),ob] with n hn10 hmac
classical
let s:=4*n/1000;let k:=(O (q2 n)).filter λd =>
 49*n/100<=#d/\#d<=52*n/100
let e (X:l n):=(O X).filter λT=>#T<=n/100000;have a:∀X:l n,#(e X)<=2^(19*n/100000+19):=λX =>
 (oo X ((zt X))).trans (ol n)
let j (d:l n):=
 ((e d).biUnion λZB =>
  (O ZB).biUnion λt =>
   (e dᶜ).biUnion λf =>
    (O (dᶜ \ f)).biUnion λi =>
     (e i).biUnion λm =>
      (e ((dᶜ \ f)\i)).image λr =>
       (i\m,d\ZB,((dᶜ \ f)\i)\r,f,m,r,t,ZB\t)).filter λq =>
  let A:=q.1;let B:=q.2.1;let C:=q.2.2.1;let f:=q.2.2.2.1;let m:=q.2.2.2.2.1;let r:=q.2.2.2.2.2.1;let t:=q.2.2.2.2.2.2.1;let b:=q.2.2.2.2.2.2.2;let Z:=f∪((m∪r)∪(t∪b));
  #A<=435*n/1000/\#C<=435*n/1000/\
  49*n/100<=#B/\#B<=51*n/100/\
  1<=#Z/\#Z<=n/100000/\
  #d=#B+#(t∪b)/\
  n-#d=#A+#C+#(m∪r)+#f/\
  Disjoint m r/\Disjoint t b/\
  Disjoint (m∪r) (t∪b)/\Disjoint f ((m∪r)∪(t∪b))/\
  Disjoint A C
have S:∀d∈k,#(j d)<=2^(n-#d)*2^(77*n/100000+76):=by
 intro d _;have h4:(2^(19*n/100000+19))^4*2^(n/100000)<=2^(77*n/100000+76):=by rw[←yg,←yf];exact y8 (by omega)
 calc #(j d)<=∑ZB∈e d,∑t∈O ZB,∑f∈e dᶜ,∑i∈(O (dᶜ \ f)),∑m∈e i,#((e ((dᶜ \ f)\i)).image _):=by refine (wk _ _).trans (qq.trans (qm λZB _=>?_));refine qq.trans (qm λt _=>?_);refine qq.trans (qm λf _=>?_);refine qq.trans (qm λi _=>?_);exact qq
  _<=∑ZB∈e d,∑_ZB1∈O ZB,∑f∈e dᶜ,∑i∈(O (dᶜ \ f)),∑_ZA1∈e i,2^(19*n/100000+19):=by apply qm;intro ZB _;apply qm;intro t _;apply qm;intro f _;apply qm;intro i _;apply qm;intro m _;exact j7.trans (a _)
  _<=∑ZB∈e d,∑_ZB1∈O ZB,∑_Z₀∈e dᶜ,2^(n-#d)*(2^(19*n/100000+19)*2^(19*n/100000+19)):=by
   apply qm;intro ZB _;apply qm;intro t _;apply qm;intro f _;have hh:#(O (dᶜ \ f))<=2^(n-#d):=by rw[qo];have hc:#(dᶜ \ f)<=#dᶜ:=qk w3;rw[jl,wt] at hc;exact y8 hc
   calc ∑i∈(O (dᶜ \ f)),∑_ZA1∈e i,2^(19*n/100000+19)=∑i∈(O (dᶜ \ f)),#(e i)*2^(19*n/100000+19):=wj rfl λ_ _=>by rw[qp,y7]
    _<=∑_Astar∈(O (dᶜ \ f)),2^(19*n/100000+19)*2^(19*n/100000+19):=qm λi _=>yd (a i)
    _=#(O (dᶜ \ f))*(2^(19*n/100000+19)*2^(19*n/100000+19)):=by rw[qp,y7]
    _<=_:=yd hh
  _<=#(e d)*(2^(n/100000)*(#(e dᶜ)*(2^(n-#d)*(2^(19*n/100000+19)*2^(19*n/100000+19))))):=by
   calc _=∑ZB∈e d,∑_ZB1∈O ZB,#(e dᶜ)*(2^(n-#d)*(2^(19*n/100000+19)*2^(19*n/100000+19))):=wj rfl λ_ _=>wj rfl λ_ _=>by rw[qp,y7]
    _=∑ZB∈e d,2^#ZB*(#(e dᶜ)*(2^(n-#d)*(2^(19*n/100000+19)*2^(19*n/100000+19)))):=wj rfl λZB _=>by rw[qp,y7,qo]
    _<=∑_ZB∈e d,2^(n/100000)*(#(e dᶜ)*(2^(n-#d)*(2^(19*n/100000+19)*2^(19*n/100000+19)))):=qm λZB l5=>yd
     (y8 (J l5).2)
    _=_:=by rw[qp,y7]
  _<=2^(19*n/100000+19)*(2^(n/100000)*(2^(19*n/100000+19)*(2^(n-#d)*(2^(19*n/100000+19)*2^(19*n/100000+19))))):=by have h1:=a d;have h2:=a dᶜ;gcongr
  _=2^(n-#d)*((2^(19*n/100000+19))^4*2^(n/100000)):=by ring
  _<=2^(n-#d)*2^(77*n/100000+76):=ye h4
let c (q:l n × l n × l n × l n ×
 l n × l n × l n × l n):=
 let A:=q.1;let B:=q.2.1;let C:=q.2.2.1;let f:=q.2.2.2.1;let m:=q.2.2.2.2.1;let r:=q.2.2.2.2.2.1;let t:=q.2.2.2.2.2.2.1;let b:=q.2.2.2.2.2.2.2;let Z:=f∪((m∪r)∪(t∪b))
 (q1 n).filter λP =>
  let F:=g1 P A B;let G:=g2 P B C;let p:=gj A B F;let v:=gl A B C F G;let D:=gk B C G
  q4 P/\vf P A B C Z/\
  ¬g9 A B C F G s/\
  #p+#v+#D < 3*n/1000/\
  ba P A B C f m r t b F G
have le:((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)) < 3*n/1000)⊆
 k.biUnion λd=>(j d).biUnion c:=by
 intro P hP;obtain⟨_,ld,A,B,C,Z,o,hm,hn,l0,l1,lg⟩:=J hP;let F:=g1 P A B;let G:=g2 P B C;let p:=gj A B F;let v:=gl A B C F G;let D:=gk B C G;let t:=Z.filter λz=>gx v (gv P A B C z);let b:=Z.filter λz=>gy v (gv P A B C z);let m:=Z.filter λz=>gz C p v D (gv P A B C z);let r:=Z.filter λz=>b5 A p v D (gv P A B C z);let f:=Z.filter λz=>b6 A B C F G p v D (gv P A B C z);have H:Disjoint t b:=by rw[qv];intro z h1 h2;have a1:=(J h1).2.1;have a2:=(J h2).2.1;omega
 have I:Disjoint m r:=by rw[qv];intro z h1 h2;have a1:=(J h1).2.2.1;have a2:=(J h2).2.2.1;omega
 have w:Disjoint (m∪r) (t∪b):=by
  rw[qv];intro z h1 h2;rcases qc h1 with h3|h5<;>rcases qc h2 with W|Y
  . have a1:=(J h3).2.2.1;have b1:=(J W).2.1;omega
  . exact (J h3).2.1 (J Y).2
  . exact (J h5).2.1 (J W).2
  . have a2:=(J h5).2.2.1;have b2:=(J Y).2.1;omega
 have y:Disjoint f ((m∪r)∪(t∪b)):=by
  rw[qv];intro z h0 la;have g:=(J h0).2;rcases qc la with ha|hb
  . rcases qc ha with h3|h5
    . exact g.2.2.2.1 (J h3).2
    . exact g.2.2.2.2 (J h5).2
  . rcases qc hb with W|Y
    . exact g.2.1 (J W).2
    . exact g.2.2.1 (J Y).2
 have U:f∪((m∪r)∪(t∪b))=Z:=by
  ext z;constructor
  . intro E;rcases qc E with h0|hr
    . exact (J h0).1
    . rcases qc hr with ha|hb
      . rcases qc ha with h|h<;>exact (J h).1
      . rcases qc hb with h|h<;>exact (J h).1
  . intro E;by_cases W:gx v (gv P A B C z)
    . exact yc (yc (yb (Q ⟨E,W⟩)))
    . by_cases Y:gy v (gv P A B C z)
      . exact yc (yc (yc (Q ⟨E,Y⟩)))
      . by_cases h3:gz C p v D (gv P A B C z)
        . exact yc (yb (yb (Q ⟨E,h3⟩)))
        . by_cases h5:b5 A p v D (gv P A B C z)
          . exact yc (yb (yc (Q ⟨E,h5⟩)))
          . exact yb (Q ⟨E,gw ld o E,W,Y,h3,h5⟩)
 let ZB:=t∪b;let d:=B∪ZB;let i:=A∪m;have u:∀T:l n,T⊆Z->Disjoint T (A∪B∪C):=λT hT=>by
  rw[qv];intro x lm lb;have hk:=hT lm;rw[o.2.1,qx] at hk;exact hk lb
 have M:Disjoint B ZB:=by
  have hd:=u ZB (wo (y9) (y9));exact qv.mpr λx h7 L =>
   qv.mp hd L (yb (yc h7))
 have hw:#ZB<=n/100000:=(qk (wo (y9) (y9))).trans o.2.2.1;have h8:#d=#B+#ZB:=qs M;have hl:d∈k:=Q ⟨q9 (w2 _),by have:=o.2.2.2.1;have:=o.2.2.2.2.1;omega⟩
 have ht:f⊆dᶜ:=λx hx=>by
  rw[qx];intro hg;rcases qc hg with h7|L
  . exact qv.mp (u f (y9)) hx
     (yb (yc h7))
  . exact qv.mp y hx (yc L)
 have hf:i⊆dᶜ \ f:=λx hx=>by
  refine qb ⟨qx.mpr λhg=>?_,λhx0=>?_⟩
  . rcases qc hx with he|V
    . rcases qc hg with h7|L
      . exact qv.mp o.1.1 he h7
      . exact qv.mp (u ZB (wo (y9) (y9)))
         L (yb (yb he))
    . rcases qc hg with h7|L
      . exact qv.mp (u m (y9)) V
         (yb (yc h7))
      . exact qv.mp w (yb V) L
  . rcases qc hx with he|V
    . exact qv.mp (u f (y9)) hx0
       (yb (yb he))
    . exact qv.mp y hx0 (yb (yb V))
 have R:(dᶜ \ f)\i=C∪r:=by
  ext x;simp only[d,i,wd,qx,wf,ku];constructor
  . intro⟨⟨⟨hB,l5⟩,h0⟩,hA,li⟩;by_cases K:x∈C
    . exact yh K
    . have hk:x∈Z:=by
       rw[o.2.1,qx];simp only[wf,ku];exact⟨⟨hA,hB⟩,K⟩
      rw[←U] at hk;rcases qc hk with h|hr
      . exact yj h h0
      . rcases qc hr with ha|hb
        . rcases qc ha with h1|h2
          . exact yj h1 li
          . exact yi h2
        . exact yj hb l5
  . intro hx;rcases hx with K|N
    . refine⟨⟨⟨λh=>qv.mp o.1.2.1 h K,
       λh=>qv.mp (u ZB (wo (y9) (y9))) h (yc K)⟩,
       λh=>qv.mp (u f (y9)) h (yc K)⟩,
       λh=>qv.mp o.1.2.2.1 h K,
       λh=>qv.mp (u m (y9)) h (yc K)⟩
    . refine⟨⟨⟨λh=>qv.mp (u r (y9)) N (yb (yc h)),
       λh=>qv.mp w (yc N) h⟩,
       λh=>qv.mp y h (yb (yc N))⟩,
       λh=>qv.mp (u r (y9)) N (yb (yb h)),
       λh=>qv.mp I h N⟩
 have l6:i\m=A:=by
  have hd:Disjoint A m:=qv.mpr λx he hx1 =>
   qv.mp (u m (y9)) hx1 (yb (yb he))
  exact jk hd
 have l7:d\ZB=B:=jk M;have l8:((dᶜ \ f)\i)\r=C:=by
  rw[R];have hd:Disjoint C r:=qv.mpr λx K hx2 =>
   qv.mp (u r (y9)) hx2 (yc K)
  exact jk hd
 have hu:ZB\t=b:=union_sdiff_cancel_left H;have l9:n-#d=#A+#C+#(m∪r)+#f:=by
  have hy:#(A∪B∪C)+#Z=n:=by rw[o.2.1,jm,wt]
  have lr:#(A∪B∪C)=#A+#B+#C:=by rw[qs (jg.mpr ⟨o.1.2.2.1,o.1.2.1⟩),qs o.1.1]
  have lw:#Z=#f+#(m∪r)+#ZB:=by rw[←U,qs y,qs w];ring
  omega
 refine qh ⟨d,hl,qh
  ⟨(A,B,C,f,m,r,t,b),?_,?_⟩⟩
 . refine Q ⟨?_,by
    dsimp only;rw[U];exact⟨hm,hn,o.2.2.2.1,o.2.2.2.2.1,l0,o.2.2.1,h8,l9,I,H,w,y,o.1.2.2.1⟩⟩
   refine qh ⟨ZB,Q ⟨q9 wn,hw⟩,qh ⟨t,q9 wm,qh ⟨f,Q ⟨q9 ht,(qk (y9)).trans o.2.2.1⟩,qh ⟨i,q9 hf,qh ⟨m,Q ⟨q9 wn,(qk (y9)).trans o.2.2.1⟩,qj ⟨r,Q ⟨q9 (by rw[R];exact wn),(qk (y9)).trans o.2.2.1⟩,?_⟩⟩⟩⟩⟩⟩;rw[l6,l7,l8,hu]
 . exact Q ⟨ya,ld,U.symm ▸ o,l1,lg,
    ⟨λz E=>(J E).2,λz E=>(J E).2,
    λz E=>(J E).2,λz E=>(J E).2,
    λz E=>(J E).2⟩⟩
have h9:∀d∈k,∀q∈j d,#(c q)*((n+1)*2^(n/10000)*2^(77*n/100000+76))<=2^(#d*(n-#d)):=by
 intro d hs ⟨A,B,C,f,m,r,t,b⟩ hq;have hp:=(J hs).2;obtain⟨_,hm,hn,ln,lo,l0,lj,lk,lc,I,H,w,y,lp⟩:=J hq;exact bd hn10 hmac hp.1 hp.2 hm hn ln lo l0 lj lk lc
  I H w y lp
have h6:∀d∈k,#((j d).biUnion c)*((n+1)*2^(n/10000))<=2^(n-#d)*2^(#d*(n-#d)):=by
 intro d hs;have lf:#((j d).biUnion c)*((n+1)*2^(n/10000))*2^(77*n/100000+76)<=(2^(n-#d)*2^(#d*(n-#d)))*2^(77*n/100000+76):=by
  calc _=#((j d).biUnion c)*((n+1)*2^(n/10000)*2^(77*n/100000+76)):=by ring
   _<=(∑q∈j d,#(c q))*((n+1)*2^(n/10000)*2^(77*n/100000+76)):=yd qq
   _=∑q∈j d,#(c q)*((n+1)*2^(n/10000)*2^(77*n/100000+76)):=wi _ _ _
   _<=∑_q∈j d,2^(#d*(n-#d)):=qm (h9 d hs)
   _=#(j d)*2^(#d*(n-#d)):=by rw[qp,y7]
   _<=(2^(n-#d)*2^(77*n/100000+76))*2^(#d*(n-#d)):=yd (S d hs)
   _=_:=by ring
 exact zy lf (by positivity)
have hy:#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)) < 3*n/1000)*((n+1)*2^(n/10000))<=
 (n+1)*q5 n:=by
 calc _<=(∑d∈k,#((j d).biUnion c))*((n+1)*2^(n/10000)):=yd ((qk le).trans qq)
  _=∑d∈k,#((j d).biUnion c)*((n+1)*2^(n/10000)):=wi _ _ _
  _<=∑d∈k,2^(n-#d)*2^(#d*(n-#d)):=qm h6
  _<=(n+1)*q5 n:=gf k
exact Nat.le_of_mul_le_mul_left (by linarith only[hy]) (Nat.succ_pos n)}
open Classical in
lemma bg {n:ℕ} (A B C:l n) (f:q0 n): #(((O (B×ˢC))×ˢ(O (A×ˢC))).filter λp =>
 p.2⊆vq A B C f p.1)<=(vk A B f)^#C:=by{
classical
let y (p:q0 n × q0 n):
 {c:Fin n // c∈C}->l n × l n:=
 λc=>(A.filter λa=>(a,c.1)∈p.2,B.filter λb=>(b,c.1)∈p.1)
let g:=wu λ_ : {c:Fin n // c∈C}=>vj A B f;have m:∀p∈((O (B×ˢC))×ˢ(O (A×ˢC))).filter
 (λp=>p.2⊆vq A B C f p.1),y p∈g:=by
 intro⟨t,w⟩ I;obtain⟨_,x⟩:=J I;rw[wv];intro⟨c,L⟩;refine Q ⟨q7 ⟨q9 (y9),q9 (y9)⟩,?_⟩;intro a K b G H;have o:(a,c)∈w:=(J K).2;have q:(b,c)∈t:=(J G).2;exact (J (x o)).2 b (J G).1 ⟨H,q⟩
have r:#g=(vk A B f)^#C:=by dsimp only[g,vk];rw[ww,prod_const,wq,zl]
rw[←r];refine qy y m ?_
intro⟨G1,M1⟩ o ⟨G2,M2⟩ q k;have z:G1⊆B×ˢC:=q8 (q6 (J o).1).1;have D:M1⊆A×ˢC:=q8 (q6 (J o).1).2;have E:G2⊆B×ˢC:=q8 (q6 (J q).1).1;have F:M2⊆A×ˢC:=q8 (q6 (J q).1).2;ext ⟨u,v⟩
. constructor<;>intro e
  . obtain⟨i,j⟩:=q6 (z e);have h:=yk Prod.snd (yl k ⟨v,j⟩);have d:=(yw.mp h u).mp (Q ⟨i,e⟩);exact (J d).2
  . obtain⟨i,j⟩:=q6 (E e);have h:=yk Prod.snd (yl k ⟨v,j⟩);have d:=(yw.mp h u).mpr (Q ⟨i,e⟩);exact (J d).2
. constructor<;>intro e
  . obtain⟨i,j⟩:=q6 (D e);have h:=yk Prod.fst (yl k ⟨v,j⟩);have d:=(yw.mp h u).mp (Q ⟨i,e⟩);exact (J d).2
  . obtain⟨i,j⟩:=q6 (F e);have h:=yk Prod.fst (yl k ⟨v,j⟩);have d:=(yw.mp h u).mpr (Q ⟨i,e⟩);exact (J d).2}
lemma bh {n a b c x y:ℕ} (S:10^6<=n) (V:435*n/1000 < a) (T:49*n/100<=b) (U:b<=51*n/100) (N:a+b+c<=n) (z:x<=a) (p:y<=b):
 let e:=55*n/10000
 let d:=33*n/10000
 (a*b+c*(x+y)<=x*y+n^2/4)/\
 (d<=x->d<=y->a*b+c*(x+y)+d^2<=x*y+n^2/4)/\
 (x < d->a*b+c*(x+y)+(e-d)*e<=x*y+(e-x)*e+n^2/4)/\
 (y < d->a*b+c*(x+y)+(e-d)*e<=x*y+e*(e-y)+n^2/4):=by{
intro e d;have K:c<=75*n/1000+2:=by omega
have L:a*(b+c)<=n^2/4:=by
 have P:4*(a*(b+c))<=n^2:=by
  have f:a+(b+c)<=n:=by omega
  have j:(a+(b+c))^2<=n^2:=y1 f 2;zify at j ⊢;nlinarith only[j,kn ((a : ℤ)- (b+c))]
 omega
have M:b*(a+c)<=n^2/4:=by
 have P:4*(b*(a+c))<=n^2:=by
  have f:b+(a+c)<=n:=by omega
  have j:(b+(a+c))^2<=n^2:=y1 f 2;zify at j ⊢;nlinarith only[j,kn ((b : ℤ)- (a+c))]
 omega
have m:a*b+c*(x+y)<=x*y+n^2/4:=by
 by_cases k:x<=c
 . by_cases i:y<=c
   . have f:x+y<=b:=by omega
     have j:a*b+c*(x+y)<=x*y+b*(a+c):=by nlinarith only[f]
     omega
   . have f:a*b+c*(x+y)<=x*y+b*(a+c):=by nlinarith only[k,i,p]
     omega
 . by_cases i:y<=c
   . have f:a*b+c*(x+y)<=x*y+a*(b+c):=by nlinarith only[k,i,z]
     omega
   . have f:c<=b:=by omega
     have j:a*b+c*(x+y)<=x*y+b*(a+c):=by nlinarith only[k,i,f]
     omega
refine⟨m,?_,?_,?_⟩
. intro q r;by_cases k:x < c
  . by_cases i:y < c
    . have f:x+y<=b:=by omega
      have j:d^2<=x*y:=by nlinarith only[q,r]
      have w:a*b+c*(x+y)+d^2<=x*y+b*(a+c):=by nlinarith only[f,j]
      omega
    . have f:d<=c:=by omega
      have j:d<=b-c:=by omega
      have w:a*b+c*(x+y)+d^2<=x*y+b*(a+c):=by
       have g:c<=b:=by omega
       zify [g] at f j q p i ⊢;nlinarith only[f,j,q,p,i]
      omega
  . by_cases i:y < c
    . have f:d<=c:=by omega
      have j:d<=a-c:=by omega
      have w:a*b+c*(x+y)+d^2<=x*y+a*(b+c):=by
       have t:c<=a:=by omega
       zify [t] at f j r z k ⊢;nlinarith only[f,j,r,z,k]
      omega
    . by_cases u:c<=d
      . have H:2*d<=b:=by omega
        have v:d<=b-c:=by omega
        have g:c<=b:=by omega
        have D:0 < (b : ℤ)- d:=by omega
        have E:((b : ℤ)- d)*((b : ℤ)*(a+c)+x*y-(a*b+c*(x+y)+d^2))>=0:=by
         have I:((b : ℤ)- d)*((b : ℤ)*(a+c)+x*y-(a*b+c*(x+y)+d^2))=((b : ℤ)- y)*(((x : ℤ)- d)*(d-c)+c*(b-2*d))+((y : ℤ)- d)*(x*(b-c)- d^2):=by ring
         rw[I];have hxs':(d : ℤ)<=x:=by exact_mod_cast q
         have hcs':(c : ℤ)<=d:=by exact_mod_cast u
         have hb2':2*(d : ℤ)<=b:=by exact_mod_cast H
         have hbc':(d : ℤ)<=(b : ℤ)- c:=by omega
         have t1:(0 : ℤ)<=((b : ℤ)- y)*(((x : ℤ)- d)*(d-c)+c*(b-2*d)):=by
          have F:(0 : ℤ)<=(b : ℤ)- y:=by omega
          have G:(0 : ℤ)<=((x : ℤ)- d)*(d-c):=by nlinarith only[hxs',hcs']
          have R:(0 : ℤ)<=(c : ℤ)*(b-2*d):=by nlinarith only[hb2']
          nlinarith only[F,G,R]
         have t2:(0 : ℤ)<=((y : ℤ)- d)*(x*(b-c)- d^2):=by
          have F:(0 : ℤ)<=(y : ℤ)- d:=by omega
          have G:(d : ℤ)^2<=x*(b-c):=by nlinarith only[hxs',hbc']
          nlinarith only[F,G]
         linarith only[t1,t2]
        have w:a*b+c*(x+y)+d^2<=x*y+b*(a+c):=by zify;nlinarith only[D,E]
        omega
      . have v:d<=b-c:=by omega
        have g:c<=b:=by omega
        have w:a*b+c*(x+y)+d^2<=x*y+b*(a+c):=by zify [g] at k i u v ⊢;nlinarith only[k,i,u,v]
        omega
. intro q;have o:(e-d)*e<=(e-x)*e:=wx e (by omega);linarith only[m,o]
. intro r;have o:(e-d)*e<=e*(e-y):=by
   rw[z3 e];exact wx e (by omega)
  linarith only[m,o]}
open Classical in
lemma bi : ∀ᶠ n:ℕ in Filter.atTop,#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) (55*n/10000))*2^(n/1000)<=
 q5 n:=by{
filter_upwards [o4,Filter.eventually_ge_atTop (10^20)] with n hmac hn20
classical
let d:=zh n;let j:=d*zh d;obtain⟨an,ah,ao,ap,M,_,_,_⟩:=hmac;have l1:0 < d:=by omega
have l4:0 < n:=by omega
have l5:10^5*j<=n:=by
 have v:d^2<=n:=by rw[sq];exact Nat.sqrt_le n
 have D:(zh d)^2<=d:=by rw[sq];exact Nat.sqrt_le d
 have h3:j^2<=n*d:=by
  calc j^2=d^2*(zh d)^2:=by dsimp only[j];ring
   _<=n*d:=wz v D
 have h4:j^4<=n^3:=by
  calc j^4=(j^2)^2:=by ring
   _<=(n*d)^2:=y1 h3 2
   _=n^2*d^2:=by ring
   _<=n^2*n:=ye v
   _=n^3:=by ring
 have h5:(10^5*j)^4<=n^4:=by
  calc (10^5*j)^4=10^20*j^4:=by ring
   _<=n*n^3:=wz hn20 h4
   _=n^4:=by ring
 exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (zo _) h5
have lz:n*j/1000<=n^2/10^8:=by
 have v:10^5*(n*j)<=n^2:=by
  calc 10^5*(n*j)=n*(10^5*j):=by ring
   _<=n*n:=wy n l5
   _=n^2:=by ring
 omega
have a0:n*d<=n^2/10^8:=by
 have v:(10^8*d)^2<=n^2:=by
  have h7:d^2<=n:=by rw[sq];exact Nat.sqrt_le n
  calc (10^8*d)^2=10^16*d^2:=by ring
   _<=10^16*n:=ye h7
   _<=n*n:=wx n (ym (by norm_num) hn20)
   _=n^2:=by ring
 have D:10^8*d<=n:=le_of_pow_le_pow_left₀ (by norm_num:2≠0) (zo _) v;have h3:10^8*(n*d)<=n^2:=by
  calc 10^8*(n*d)=n*(10^8*d):=by ring
   _<=n*n:=wy n D
   _=n^2:=by ring
 omega
let i:=55*n/10000;let m:=33*n/10000;let k:=((O (q2 n))×ˢ
 (O (q2 n))×ˢ(O (q2 n))).filter λq =>
 Disjoint q.1 q.2.1/\Disjoint q.2.1 q.2.2/\Disjoint q.1 q.2.2/\
 435*n/1000 < #(q.1)/\49*n/100<=#(q.2.1)/\#(q.2.1)<=51*n/100/\
 #((q.1∪q.2.1∪q.2.2)ᶜ)<=n/100000
let x (q:l n × l n × l n):=
 (q1 n).filter λP =>
  q4 P/\vf P q.1 q.2.1 q.2.2 (q.1∪q.2.1∪q.2.2)ᶜ/\
  g8 q.1 q.2.1 (g1 P q.1 q.2.1) i
have lg:((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) i)⊆
 k.biUnion x:=by
 intro P hP;obtain⟨_,hz,A,B,C,Z,u,Y,hs⟩:=J hP;have l6:Z=(A∪B∪C)ᶜ:=u.2.1;refine qh ⟨(A,B,C),Q
  ⟨q7 ⟨q9 (w2 _),q7 ⟨q9 (w2 _),q9 (w2 _)⟩⟩,u.1.1,u.1.2.1,u.1.2.2.1,Y,u.2.2.2.1,u.2.2.2.2.1,l6 ▸ u.2.2.1⟩,
  Q ⟨ya,hz,l6 ▸ u,hs⟩⟩
have hj:∀q∈k,#(x q)*2^(4*n+n/1000)<=2^(n^2/4):=by
 intro⟨A,B,C⟩ hq;obtain⟨_,lr,ls,lt,Y,lu,lv,la⟩:=J hq;dsimp only at lr ls lt Y lu lv la;let Z:=(A∪B∪C)ᶜ;have l2:#A+#B+#C<=n:=by have v:#(A∪B∪C)<=n:=(zt _);rw[qs (jg.mpr ⟨lt,ls⟩),qs lr] at v;exact v
 have ai:#C<=n:=by omega
 have a1:#A+#B<=n:=by omega
 let y:=(O (A×ˢB)).filter λG=>g8 A B G i;have hk:#(x (A,B,C))<=(∑G∈y,(vk A B G)^#C)*(4^#Z*2^(#Z*n)):=by
  have lh:x (A,B,C)⊆y.biUnion λG =>
   (((O (B×ˢC))×ˢ(O (A×ˢC))).filter λp=>p.2⊆vq A B C G p.1).biUnion λp =>
    (q1 n).filter λP =>
     q4 P/\vf P A B C Z/\
     g1 P A B=G/\g2 P B C=p.1/\g3 P A C=p.2:=by
   intro P hP;obtain⟨_,hz,u,hs⟩:=J hP;exact qh ⟨g1 P A B,Q ⟨q9 (y9),hs⟩,qh ⟨(g2 P B C,g3 P A C),Q ⟨q7 ⟨q9 (y9),q9 (y9)⟩,g4 hz A B C⟩,Q ⟨ya,hz,u,rfl,rfl,rfl⟩⟩⟩
  rw[wi];refine (qk lh).trans (qq.trans (qm λG _=>?_))
  calc _<=∑_p∈((O (B×ˢC))×ˢ(O (A×ˢC))).filter (λp=>p.2⊆vq A B C G p.1),(4^#Z*2^(#Z*n)):=qq.trans (qm λp _=>g5 A B C Z G p.1 p.2)
   _=_:=by rw[qp,y7]
   _<=_:=yd (bg A B C G)
 let t:=(yo:Finset Bool)×ˢ(O A×ˢO B)×ˢ(O A×ˢO B);let o (cfg:Bool × (l n × l n)× (l n × l n)):=
  y.filter λG =>
   let r:=cfg.1;let S:=cfg.2.1.1;let T:=cfg.2.1.2;let f:=cfg.2.2.1;let g:=cfg.2.2.2;
   #S=i/\#T=i/\
   (if r then ∀a∈S,∀b∈T,(a,b)∈G else ∀a∈S,∀b∈T,(a,b)∉G)/\
   #(G∩(f×ˢg))<=n*d/\
   vk A B G<=((n+1)^2*(n+1)^(n/d))*2^(#f+#g)
 have l3:y⊆t.biUnion o:=by
  intro G hG;obtain⟨_,S,T,hw,hx,N,R,K⟩:=J hG;obtain⟨f,g,L,M,_,_,hi,lc⟩:=o0 A B G d l1;have F:#(G∩(f×ˢg))<=n*d:=hi.trans (wx d (by
   have:=qk L;omega))
  have c:vk A B G<=((n+1)^2*(n+1)^(n/d))*2^(#f+#g):=by have hm:#A+#B<=n:=a1;have hK:(#A+#B)/ d<=n/d:=zb hm;have v:((#A+#B)/ d+1)^2<=(n+1)^2:=y1 (by have:=zc (#A+#B) d;omega) 2;have D:(#A+#B+1)^((#A+#B)/ d)<=(n+1)^(n/d):=(y1 (by omega) _).trans (y0 (by omega) hK);exact lc.trans (yd (wz v D))
  rcases K with aq|ll
  . exact qh ⟨(false,(S,T),(f,g)),
     q7 ⟨ya,q7
      ⟨q7 ⟨q9 hw,q9 hx⟩,q7 ⟨q9 L,q9 M⟩⟩⟩,
     Q ⟨hG,N,R,aq,F,c⟩⟩
  . exact qh ⟨(true,(S,T),(f,g)),
     q7 ⟨ya,q7
      ⟨q7 ⟨q9 hw,q9 hx⟩,q7 ⟨q9 L,q9 M⟩⟩⟩,
     Q ⟨hG,N,R,ll,F,c⟩⟩
 have w:108*n^2/10^7<=m^2/\108*n^2/10^7<=(i-m)*i/\108*n^2/10^7<=i^2:=by
  have v:329*n/100000<=m:=by omega
  have D:219*n/100000<=i-m:=by omega
  have h3:549*n/100000<=i:=by omega
  have li:3299*n<=10^6*m:=by omega
  have hv:5499*n<=10^6*i:=by omega
  have a2:2199*n<=10^6*(i-m):=by omega
  refine⟨?_,?_,?_⟩
  . have h7:(3299*n)^2<=(10^6*m)^2:=y1 li 2;have hsq':1088*10^4*n^2<=10^12*m^2:=by nlinarith only[h7]
    omega
  . have hl:(2199*n)*(5499*n)<=(10^6*(i-m))*(10^6*i):=
     wz a2 hv
    have hmul':1200*10^4*n^2<=10^12*((i-m)*i):=by nlinarith only[hl]
    omega
  . have h7:(5499*n)^2<=(10^6*i)^2:=y1 hv 2;have hsq':3000*10^4*n^2<=10^12*i^2:=by nlinarith only[h7]
    omega
 have U:∀cfg∈t,(∑G∈o cfg,(vk A B G)^#C)*2^(108*n^2/10^7)<=((n+1)^2*(n+1)^(n/d))^n*((n*d+1)*(n^2)^(n*d))*2^(n^2/4+n*d):=by
  intro⟨r,⟨S,T⟩,⟨f,g⟩⟩ ab;obtain⟨_,D⟩:=q6 ab;obtain⟨lw,ld⟩:=q6 D;have hw:S⊆A:=q8 (q6 lw).1;have hx:T⊆B:=q8 (q6 lw).2;have L:f⊆A:=q8 (q6 ld).1;have M:g⊆B:=q8 (q6 ld).2;by_cases ln:(o (r,(S,T),(f,g))).Nonempty
  . obtain⟨ac,lm⟩:=ln;obtain⟨_,N,R,hu,l0,_⟩:=J lm;dsimp only at N R hu l0;let E:=(f×ˢg)∪(S×ˢT);have hy:E⊆A×ˢB:=wo (product_subset_product L M)
     (product_subset_product hw hx)
    have lo:#(o (r,(S,T),(f,g)))<=2^(#A*#B-#E)*((n*d+1)*(n^2)^(n*d)):=by
     let lp:=(O ((A×ˢB)\E));let h8:=(O ((f×ˢg)\(S×ˢT))).filter λH=>#H<=n*d;let ψ (G:q0 n):=(G\E,G∩((f×ˢg)\(S×ˢT)));have lj:∀G∈o (r,(S,T),(f,g)),ψ G∈lp×ˢh8:=by intro G hG;obtain⟨ar,_,_,_,ad,_⟩:=J hG;have a4:G⊆A×ˢB:=q8 (J ar).1;refine q7 ⟨q9 (ji a4 (j8 _)),Q ⟨q9 z9,?_⟩⟩;exact (qk (inter_subset_inter_left w3)).trans ad
     have V:#(lp×ˢh8)<=2^(#A*#B-#E)*((n*d+1)*(n^2)^(n*d)):=by rw[qn,qo,qu hy,qn];exact ye (o8 l4 _ (n*d))
     refine (qy ψ lj ?_).trans V;intro ay ae az af le;obtain⟨_,_,_,h0,_,_⟩:=J ae;obtain⟨_,_,_,h6,_,_⟩:=J af;simp only[ψ,yx] at le;ext e;by_cases lq:e∈E
     . by_cases hn:e∈S×ˢT
       . obtain⟨ha,hb⟩:=q6 hn;cases r
         . simp only[j9,↓reduceIte] at h0 h6;exact⟨λh=>yj h (h0 e.1 ha e.2 hb),λh=>yj h (h6 e.1 ha e.2 hb)⟩
         . simp only[↓reduceIte] at h0 h6;exact⟨λ_=>h6 e.1 ha e.2 hb,λ_=>h0 e.1 ha e.2 hb⟩
       . have h9:e∈(f×ˢg)\(S×ˢT):=
          qb ⟨(qc lq).elim id (λh=>yj h hn),hn⟩
         have h:=yw.mp le.2 e;simp only[ws,h9,and_true] at h;exact h
     . have h:=yw.mp le.1 e;simp only[wd,lq,kr,and_true] at h;exact h
    have I:=bh an Y lu lv l2 (qk L) (qk M);have as:#E<=#A*#B:=(qk hy).trans (by rw[qn]);have a5:#A*#B-#E+#C*(#f+#g)+108*n^2/10^7 <=n^2/4+n*d:=by
     dsimp only at I;cases r
     ·
      have a6:#f*#g<=#E:=(by rw[qn]:#f*#g=#(f×ˢg)).trans_le
       (qk wm)
      by_cases aj:#f < m
      . have l7:i-#f<=#(S\f):=by
         have v:#(S∩f)<=#f:=qk z9;have D:#(S\f)+#(S∩f)=#S:=card_sdiff_add_card_inter S f;omega
        have W:Disjoint (f×ˢg) ((S\f)×ˢT):=by rw[qv];intro e h9 lf;exact (qa (q6 lf).1).2 (q6 h9).1
        have X:(f×ˢg)∪((S\f)×ˢT)⊆E:=wo wm
         ((product_subset_product w3 (j8 _)).trans wn)
        have z:#f*#g+(i-#f)*i<=#E:=by have hc:=qk X;rw[qs W,qn,qn,R] at hc;exact (za (wx i l7) _).trans hc
        have hg:=I.2.2.1 aj;dsimp only[i,m] at w z ⊢;omega
      . by_cases ak:#g < m
        . have l9:i-#g<=#(T\g):=by
           have v:#(T∩g)<=#g:=qk z9;have D:#(T\g)+#(T∩g)=#T:=card_sdiff_add_card_inter T g;omega
          have W:Disjoint (f×ˢg) (S×ˢ(T\g)):=by rw[qv];intro e h9 lf;exact (qa (q6 lf).2).2 (q6 h9).2
          have X:(f×ˢg)∪(S×ˢ(T\g))⊆E:=wo wm
           ((product_subset_product (j8 _) w3).trans wn)
          have z:#f*#g+i*(i-#g)<=#E:=by have hc:=qk X;rw[qs W,qn,qn,N] at hc;exact (za (wy i l9) _).trans hc
          have hg:=I.2.2.2 ak;dsimp only[i,m] at w z ⊢;omega
        . have hg:=I.2.1 (by omega) (by omega);dsimp only[i,m] at w ⊢;omega
     ·
      simp only[↓reduceIte] at hu;have hd:S×ˢT⊆ac:=λe he=>by
       obtain⟨ha,hb⟩:=q6 he;exact hu e.1 ha e.2 hb
      have ag:#((f×ˢg)∩(S×ˢT))<=n*d:=(qk (inter_subset_inter (j8 _) hd)).trans
       (by rw[inter_comm];exact l0)
      have lk:=card_union_add_card_inter (f×ˢg) (S×ˢT);rw[qn,qn,N,R,←sq] at lk;have al:#E=#((f×ˢg)∪(S×ˢT)):=rfl;have z:#f*#g+i^2<=#E+n*d:=by omega
      have hg:=I.1;dsimp only[i,m] at w z ⊢;omega
    calc (∑G∈o (r,(S,T),(f,g)),(vk A B G)^#C)*2^(108*n^2/10^7)<=(∑_G∈o (r,(S,T),(f,g)),(((n+1)^2*(n+1)^(n/d))*2^(#f+#g))^#C)*2^(108*n^2/10^7):=yd (qm λG hG =>
          y1 (J hG).2.2.2.2.2 _)
     _=#(o (r,(S,T),(f,g)))*(((n+1)^2*(n+1)^(n/d))^#C*2^(#C*(#f+#g)))*2^(108*n^2/10^7):=by rw[qp,y7,mul_pow,←yg,z3 (#f+#g)]
     _<=(2^(#A*#B-#E)*((n*d+1)*(n^2)^(n*d)))*(((n+1)^2*(n+1)^(n/d))^n*2^(#C*(#f+#g)))*2^(108*n^2/10^7):=by have v:((n+1)^2*(n+1)^(n/d))^#C<=((n+1)^2*(n+1)^(n/d))^n:=y0 (by positivity) ai;gcongr
     _=((n+1)^2*(n+1)^(n/d))^n*((n*d+1)*(n^2)^(n*d))*2^(#A*#B-#E+#C*(#f+#g)+108*n^2/10^7):=by simp only[yf];ring
     _<=((n+1)^2*(n+1)^(n/d))^n*((n*d+1)*(n^2)^(n*d))*2^(n^2/4+n*d):=ye (y8 a5)
  . rw[not_nonempty_iff_eq_empty.mp ln,jx,zero_mul];exact zo _
 have hf:#t<=2^(2*n+1):=by
  simp only[t,qn,wq,jo,qo]
  calc 2*((2^#A*2^#B)*(2^#A*2^#B))=2^(2*(#A+#B)+1):=by simp only[yf,pow_one,two_mul];ring
   _<=2^(2*n+1):=y8 (by omega)
 have am:4^#Z*2^(#Z*n)<=2^(2*(n/100000)+(n/100000)*n):=by
  have h4:4^#Z=2^(2*#Z):=by rw[show 4=2^2 by norm_num,←yg]
  have hZle':#Z<=n/100000:=la;rw[h4,←yf];exact y8 (by
   have v:#Z*n<=(n/100000)*n:=wx n hZle';omega)
 have ho:(n+1)+n*j/1000+n*d+(2*(n/100000)+(n/100000)*n)+(4*n+n/1000)<=108*n^2/10^7:=by
  have v:(n/100000)*n<=n^2/100000:=by
   have ha:(n/100000)*100000<=n:=y2 n 100000;have hb:(n/100000)*n*100000<=n^2:=by
    calc (n/100000)*n*100000=((n/100000)*100000)*n:=by ring
     _<=n*n:=wx n ha
     _=n^2:=by ring
   omega
  have D:10^10*n<=n^2:=by
   calc 10^10*n<=n*n:=wx n (ym (by norm_num) hn20)
    _=n^2:=by ring
  omega
 have hl:#(x (A,B,C))*2^(4*n+n/1000)*2^(108*n^2/10^7)<=2^(n^2/4)*2^(108*n^2/10^7):=by
  have lb:(∑G∈y,(vk A B G)^#C)*2^(108*n^2/10^7)<=#t*(((n+1)^2*(n+1)^(n/d))^n*((n*d+1)*(n^2)^(n*d))*2^(n^2/4+n*d)):=by
   calc (∑G∈y,(vk A B G)^#C)*2^(108*n^2/10^7)<=(∑cfg∈t,∑G∈o cfg,(vk A B G)^#C)*2^(108*n^2/10^7):=yd ((sum_le_sum_of_subset l3).trans (o6 _ _ _))
    _=∑cfg∈t,(∑G∈o cfg,(vk A B G)^#C)*2^(108*n^2/10^7):=wi _ _ _
    _<=∑_cfg∈t,((n+1)^2*(n+1)^(n/d))^n*((n*d+1)*(n^2)^(n*d))*2^(n^2/4+n*d):=qm U
    _=_:=by rw[qp,y7]
  calc #(x (A,B,C))*2^(4*n+n/1000)*2^(108*n^2/10^7)<=((∑G∈y,(vk A B G)^#C)*2^(108*n^2/10^7))*((4^#Z*2^(#Z*n))*2^(4*n+n/1000)):=by have v:=wx (2^(4*n+n/1000)*2^(108*n^2/10^7)) hk;linarith only[v]
   _<=(2^(2*n+1)*(((n+1)^2*(n+1)^(n/d))^n*((n*d+1)*(n^2)^(n*d))*2^(n^2/4+n*d)))*(2^(2*(n/100000)+(n/100000)*n)*2^(4*n+n/1000)):=by have v:=lb.trans (yd hf);exact wz v (yd am)
   _=2^(n+1)*(((n+1)^2*(n+1)^(n/d))^n*(2^n*(n*d+1)*(n^2)^(n*d)))*2^(n^2/4+n*d)*2^(2*(n/100000)+(n/100000)*n)*2^(4*n+n/1000):=by
    rw[show 2*n+1=(n+1)+n by ring,yf];ring
   _<=2^(n+1)*2^(n*j/1000)*2^(n^2/4+n*d)*2^(2*(n/100000)+(n/100000)*n)*2^(4*n+n/1000):=by gcongr
   _=2^(n^2/4)*2^((n+1)+n*j/1000+n*d +(2*(n/100000)+(n/100000)*n)+(4*n+n/1000)):=by simp only[yf];ring
   _<=2^(n^2/4)*2^(108*n^2/10^7):=ye (y8 ho)
 exact zy hl (by positivity)
have hr:#k<=2^(3*n):=by
 refine (wk _ _).trans ?_
 simp only[qn,qo,wq,wt];rw[←yf,←yf];exact le_of_eq (by congr 1;ring)
have a8:#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) i)*
 2^(4*n+n/1000)<=2^(3*n)*2^(n^2/4):=by
 calc _<=(∑q∈k,#(x q))*2^(4*n+n/1000):=yd ((qk lg).trans qq)
  _=∑q∈k,#(x q)*2^(4*n+n/1000):=wi _ _ _
  _<=∑_q∈k,2^(n^2/4):=qm hj
  _=#k*2^(n^2/4):=by rw[qp,y7]
  _<=2^(3*n)*2^(n^2/4):=yd hr
have a9:#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) i)*2^(n/1000)*2^(3*n)<=
 2^(n^2/4)*2^(3*n):=by
 calc _=#((q1 n).filter λP =>
       q4 P/\
       ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) i)*2^(3*n+n/1000):=by
       rw[yf];ring
  _<=#((q1 n).filter λP =>
   q4 P/\
   ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) i)*2^(4*n+n/1000):=
   ye (y8 (by omega))
  _<=2^(3*n)*2^(n^2/4):=a8
  _=2^(n^2/4)*2^(3*n):=z3 _ _
exact (zy a9 (by positivity)).trans (kx n)}
def bj {n:ℕ} (A B:l n) (G_AB:q0 n):l n:=B.filter λy=>vu G_AB A y<=#A/4\/#A-#A/4<=vu G_AB A y
open Classical in
lemma bk {n:ℕ} (hn:10^6<=n) {A B e f:l n} (Y:e⊆A) (Z:f⊆B) (hf:435*n/1000 < #A) (ho:49*n/100<=#B): #((O (A×ˢB)).filter λG=>e⊆gj A B G/\f⊆bj A B G)*2^(max #e #f*(80*n/1000))<=2^(#A*#B):=by{
classical
have c:∀(U V U_sub:l n),U_sub⊆U->435*n/1000<=#V->#((O (U×ˢV)).filter λG =>
 ∀u∈U_sub,vt G V u<=#V/4\/#V-#V/4<=vt G V u)*
 2^(#U_sub*(80*n/1000))<=2^(#U*#V):=by
 intro U V U_sub m hV;let d:=(O V).filter λS=>#S<=#V/4\/#V-#V/4<=#S;have H:#d*2^(3*#V/16)<=2*2^#V:=by
  have I:#d =∑k∈(yp (#V+1)).filter (λk=>k<=#V/4\/#V-#V/4<=k),(#V).choose k:=by
   rw[j0,←qz (g:=Finset.card)
    (t:=(yp (#V+1)).filter (λk=>k<=#V/4\/#V-#V/4<=k))]
   . apply wj rfl;intro k hk;have hsub':d.filter (λS=>#S=k)=V.powersetCard k:=by
      ext S;simp only[d,wa,wc,w8];have h0:=(J hk).2;exact⟨λ⟨⟨x,_⟩,hck⟩=>⟨x,hck⟩,λ⟨x,hck⟩=>⟨⟨x,hck ▸ h0⟩,hck⟩⟩
     rw[hsub',qp,y7,mul_one,wp]
   . intro S hS;obtain⟨x,W⟩:=J hS;exact Q ⟨w7.mpr
      (z1 (qk (q8 x))),W⟩
  rw[I];exact od #V
 let φ (G:q0 n):{u:Fin n // u∈U}->l n:=
  λu=>V.filter λv=>(u.1,v)∈G
 let i:=wu λu : {u:Fin n // u∈U} =>
  if u.1∈U_sub then d else (O V)
 have K:∀G∈(O (U×ˢV)).filter (λG =>
  ∀u∈U_sub,vt G V u<=#V/4\/#V-#V/4<=vt G V u),φ G∈i:=by
  intro G F;obtain⟨_,z⟩:=J F;rw[wv];intro⟨u,r⟩;by_cases hu':u∈U_sub
  . simp only[hu',↓reduceIte];exact Q ⟨q9 (y9),z u hu'⟩
  . simp only[hu',↓reduceIte];exact q9 (y9)
 have L:#((O (U×ˢV)).filter λG =>
  ∀u∈U_sub,vt G V u<=#V/4\/#V-#V/4<=vt G V u)<=#i:=by
  refine qy φ K ?_
  intro G1 w G2 o D;have h5:G1⊆U×ˢV:=q8 (J w).1;have h6:G2⊆U×ˢV:=q8 (J o).1;ext ⟨u,v⟩;constructor<;>intro j
  . obtain⟨r,X⟩:=q6 (h5 j);exact (J ((yw.mp (yl D ⟨u,r⟩) v).mp
     (Q ⟨X,j⟩))).2
  . obtain⟨r,X⟩:=q6 (h6 j);exact (J ((yw.mp (yl D ⟨u,r⟩) v).mpr
     (Q ⟨X,j⟩))).2
 have M:#i=#d^#U_sub*(2^#V)^(#U-#U_sub):=by
  dsimp only[i];rw[ww];have N:∏u : {u:Fin n // u∈U},#(if u.1∈U_sub then d else (O V))=∏u∈U,(if u∈U_sub then #d else 2^#V):=by rw[prod_coe_sort U (λu=>#(if u∈U_sub then d else (O V)))];apply prod_congr rfl;intro u _;by_cases r:u∈U_sub<;>simp[r,card_powerset]
  rw[N,←prod_filter_mul_prod_filter_not U (λu=>u∈U_sub)];have h7:U.filter (λu=>u∈U_sub)=U_sub:=by ext u;simp only[wa];exact⟨λh=>h.2,λh=>⟨m h,h⟩⟩
  have h8:U.filter (λu=>u∉U_sub)=U\U_sub:=by ext u;simp only[wa,wd]
  rw[h7,h8];have h9:∏u∈U_sub,(if u∈U_sub then #d else 2^#V)=#d^#U_sub:=by rw[prod_congr rfl λu r=>if_pos r,prod_const]
  have hb:∏u∈U\U_sub,(if u∈U_sub then #d else 2^#V)=(2^#V)^(#U-#U_sub):=by rw[prod_congr rfl λu r=>if_neg (qa r).2,prod_const,qu m]
  rw[h9,hb]
 have P:#d*2^(80*n/1000)<=2^#V:=by
  have w:80*n/1000+1<=3*#V/16:=by omega
  have o:#d*2^(80*n/1000)*2<=#d*2^(3*#V/16):=by rw[z4,←pow_succ];exact ye (y8 w)
  have h3:#d*2^(80*n/1000)*2<=2^#V*2:=by linarith only[o,H]
  exact zy h3 (by norm_num)
 calc _<=#i*2^(#U_sub*(80*n/1000)):=yd L
  _=(#d*2^(80*n/1000))^#U_sub*(2^#V)^(#U-#U_sub):=by rw[M,mul_pow,←yg,←yg,z3 (80*n/1000) #U_sub];ring
  _<=(2^#V)^#U_sub*(2^#V)^(#U-#U_sub):=yd (y1 P _)
  _=(2^#V)^(#U_sub+(#U-#U_sub)):=by rw[←yf]
  _=2^(#U*#V):=by rw[Nat.add_sub_of_le (qk m),←yg,z3]
by_cases E:#f<=#e
. rw[max_eq_left E];have m:((O (A×ˢB)).filter λG=>e⊆gj A B G/\f⊆bj A B G)⊆(O (A×ˢB)).filter λG =>
   ∀a∈e,vt G B a<=#B/4\/#B-#B/4<=vt G B a:=by
   intro G F;obtain⟨w,o,_⟩:=J F;exact Q ⟨w,λa ha=>(J (o ha)).2⟩
  exact (yd (qk m)).trans (c A B e Y (by omega))
. rw[max_eq_right (le_of_not_ge E)];have R:#((O (A×ˢB)).filter λG=>e⊆gj A B G/\f⊆bj A B G)<=#((O (B×ˢA)).filter λG' =>
   ∀y∈f,vt G' A y<=#A/4\/#A-#A/4<=vt G' A y):=by
   refine qy (λG=>G.image Prod.swap) ?_ ?_
   . intro G F;obtain⟨hc,_,T⟩:=J F;refine Q ⟨q9 ?_,?_⟩
     . intro p hp;obtain⟨q,hq,rfl⟩:=qi hp;obtain⟨hd,he⟩:=q6 (q8 hc hq);exact q7 ⟨he,hd⟩
     . intro y hy;have z:vt (G.image Prod.swap) A y=vu G A y:=by
        dsimp only[vt,vu];congr 1;ext a;simp only[wa,wh,Prod.swap,yx];exact⟨λ⟨ha,⟨⟨u,v⟩,j,w,o⟩⟩=>⟨ha,w ▸ o ▸ j⟩,λ⟨ha,hay⟩=>⟨ha,⟨(a,y),hay,rfl,rfl⟩⟩⟩
       rw[z];exact (J (T hy)).2
   . intro G1 _ G2 _ D;ext ⟨a,b⟩;have h:=yw.mp D (b,a);simp only[wh,Prod.swap,yx] at h;exact⟨λw=>by obtain⟨⟨u,v⟩,j,rfl,rfl⟩:=h.mp ⟨(a,b),w,rfl,rfl⟩;exact j,λo=>by obtain⟨⟨u,v⟩,j,rfl,rfl⟩:=h.mpr ⟨(a,b),o,rfl,rfl⟩;exact j⟩
  have o:=(yd R).trans (c B A f Z (by omega))
  rwa [z3 #B #A] at o}
open Classical in
lemma bl {n:ℕ} (Y:10^7<=n) {A B:l n} {d:q0 n} (Z:#A<=51*n/100+1) (hd:#B<=51*n/100) (G:¬g8 A B d (55*n/10000)): #((vj A B d).filter λp =>
 ¬(p.2⊆bj A B d)/\¬(p.1⊆gj A B d))<=
 2^(431*n/1000):=by{
classical
let e:=55*n/10000;let N:=51*n/100+1;let f:=gj A B d;let g:=bj A B d;have hBu':#B<=N:=by omega
have t:n+1<=2^(n/100000):=bc (ym (by norm_num) Y);have u:∀X:l n,#X<=N->#((O X).filter λS=>#S < e)<=2^(444*n/10000):=by
 intro X h3;have v:((O X).filter λS=>#S < e)⊆((O X).filter λS=>#S<=N/92):=λS hS=>Q ⟨(J hS).1,by have:=(J hS).2;omega⟩
 exact ((qk v).trans ((oo X h3).trans (oi N))).trans
  (y8 (by omega))
have i:∀(X K:l n),K⊆X->#((O X).filter λS=>Disjoint S K)<=2^(#X-#K):=by
 intro X K h4;have v:((O X).filter λS=>Disjoint S K)⊆(O (X\K)):=λS hS =>
  q9 λx hx=>qb
   ⟨q8 (J hS).1 hx,qv.mp (J hS).2 hx⟩
 exact (qk v).trans (by rw[qo,qu h4])
let F1:=(A\f).biUnion λa =>
 ((O A).filter λTA=>#TA < e)×ˢ
 ((O B).filter λSB=>Disjoint SB (B.filter λy=>(a,y)∈d))
let F2:=(B\g).biUnion λy =>
 ((O A).filter λTA=>Disjoint TA (A.filter λa=>(a,y)∈d))×ˢ
 ((O B).filter λSB=>#SB < e)
have R:((vj A B d).filter λp=>¬(p.2⊆g)/\¬(p.1⊆f))⊆F1∪F2:=by
 intro⟨TA,SB⟩ hp;obtain⟨V,D,E⟩:=J hp;obtain⟨F,j⟩:=J V;have z:TA⊆A:=q8 (q6 F).1;have c:SB⊆B:=q8 (q6 F).2;have k:#TA < e\/#SB < e:=by by_contra H;push Not at H;obtain⟨S,I,h5⟩:=wl H.1;obtain⟨T,L,h6⟩:=wl H.2;exact G ⟨S,T,I.trans z,L.trans c,h5,h6,yh λa W b hb=>j a (I W) b (L hb)⟩
 rcases k with M|P
 . rw[yu] at E;obtain⟨a,m,o⟩:=E;refine yb (qh ⟨a,qb ⟨z m,o⟩,q7 ⟨Q ⟨q9 z,M⟩,Q ⟨q9 c,qv.mpr λy q hyN =>
    j a m y q (J hyN).2⟩⟩⟩)
 . rw[yu] at D;obtain⟨y,q,r⟩:=D;refine yc (qh ⟨y,qb ⟨c q,r⟩,q7 ⟨Q ⟨q9 z,qv.mpr λa m haN =>
    j a m y q (J haN).2⟩,
    Q ⟨q9 c,P⟩⟩⟩)
have h0:#F1<=2^(430*n/1000):=by
 calc #F1<=∑a∈A\f,#((O A).filter λTA=>#TA < e)*#((O B).filter λSB=>Disjoint SB (B.filter λy=>(a,y)∈d)):=qq.trans (qm λ_ _=>by rw[qn])
  _<=∑_a∈A\f,2^(444*n/10000)*2^(#B-#B/4):=by
   apply qm;intro a W;obtain⟨h7,o⟩:=qa W;have w:#B/4<=vt d B a:=by by_contra k;push Not at k;exact o (Q ⟨h7,yh k.le⟩)
   exact wz (u A Z)
    ((i B _ (y9)).trans (y8 (by dsimp only[vt] at w;omega)))
  _=#(A\f)*(2^(444*n/10000)*2^(#B-#B/4)):=by rw[qp,y7]
  _<=2^(n/100000)*(2^(444*n/10000)*2^(#B-#B/4)):=by have U:#(A\f)<=n+1:=((zt _)).trans (y4 n);exact yd (U.trans t)
  _=2^(n/100000+444*n/10000+(#B-#B/4)):=by simp only[yf];ring
  _<=2^(430*n/1000):=y8 (by omega)
have h2:#F2<=2^(430*n/1000):=by
 calc #F2<=∑y∈B\g,#((O A).filter λTA=>Disjoint TA (A.filter λa=>(a,y)∈d))*#((O B).filter λSB=>#SB < e):=qq.trans (qm λ_ _=>by rw[qn])
  _<=∑_y∈B\g,2^(#A-#A/4)*2^(444*n/10000):=by
   apply qm;intro y hy;obtain⟨h8,r⟩:=qa hy;have w:#A/4<=vu d A y:=by by_contra k;push Not at k;exact r (Q ⟨h8,yh k.le⟩)
   exact wz
    ((i A _ (y9)).trans (y8 (by dsimp only[vu] at w;omega)))
    (u B hBu')
  _=#(B\g)*(2^(#A-#A/4)*2^(444*n/10000)):=by rw[qp,y7]
  _<=2^(n/100000)*(2^(#A-#A/4)*2^(444*n/10000)):=by have U:#(B\g)<=n+1:=((zt _)).trans (y4 n);exact yd (U.trans t)
  _=2^(n/100000+(#A-#A/4)+444*n/10000):=by simp only[yf];ring
  _<=2^(430*n/1000):=y8 (by omega)
calc _<=#(F1∪F2):=qk R
 _<=#F1+#F2:=qr _ _
 _<=2^(430*n/1000)+2^(430*n/1000):=z0 h0 h2
 _=2^(430*n/1000+1):=by rw[pow_succ];ring
 _<=2^(431*n/1000):=y8 (by omega)}
def bm {n:ℕ} (B B_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=if sig.1.val=0 then B\sig.2.2.1⊆B_bad else sig.2.2.1⊆B_bad
def bn {n:ℕ} (A B A_bad B_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=¬bm B B_bad sig/\if sig.1.val=0\/sig.1.val=3 then sig.2.1⊆A_bad else A\sig.2.1⊆A_bad
def bo {n:ℕ} (A B C:l n) (G_AB:q0 n) (sig:Fin 4 × l n × l n × l n):Prop:=
 let t:=sig.1.val
 let SA:=sig.2.1;let SB:=sig.2.2.1;let SC:=sig.2.2.2
 SA⊆A/\SB⊆B/\SC⊆C/\
 ((t=0/\∀a∈SA,∀y∈B,(a,y)∈G_AB->y∈SB)\/(t=1/\∀y∈SB,∀a∈A,(a,y)∈G_AB->a∈SA)\/(t=2/\∀y∈SB,∀a∈A,(a,y)∈G_AB->a∈SA)\/(t=3/\∀a∈SA,∀y∈SB,(a,y)∈G_AB))
lemma bp {n:ℕ} {A B C:l n} {d e:q0 n} {sig:Fin 4 × l n × l n × l n} (h:gu A B C d e sig):bo A B C d sig:=by{
refine⟨h.1,h.2.1,h.2.2.1,?_⟩;have k:=sig.1.isLt;by_cases f:sig.1.val=0
. exact yh ⟨f,(h.2.2.2.1 f).2.1⟩
. by_cases g:sig.1.val=1
  . exact yi (yh ⟨g,λy hy a ha hab=>(h.2.2.2.2.1 g).2.1 a ha y hy hab⟩)
  . by_cases i:sig.1.val=2
    . exact yi (yi (yh ⟨i,λy hy a ha hab=>(h.2.2.2.2.2.1 i).2.2.1 a ha y hy hab⟩))
    . have j:sig.1.val=3:=by omega
      exact yi (yi (yi ⟨j,(h.2.2.2.2.2.2 j).2.2.1⟩))}
def bq {n:ℕ} (A B C:l n) (G_AB:q0 n) (A_bad B_bad:l n) (sig:Fin 4 × l n × l n × l n):Prop:=bo A B C G_AB sig/\¬bm B B_bad sig/\¬bn A B A_bad B_bad sig
open Classical in
lemma br {n:ℕ} (ld:10^7<=n) {A B C:l n} {d:q0 n} (lo:435*n/1000 < #A) (lq:49*n/100<=#B) (lr:#B<=51*n/100) (lc:#A+#B+#C<=n) (U:¬g8 A B d (55*n/10000)): #((q3×ˢO A×ˢO B×ˢO C).filter λsig =>
 bq A B C d (gj A B d) (bj A B d) sig)<=
 2^(488*n/1000):=by{
classical
let o:=55*n/10000;let N:=51*n/100+1;let e:=gj A B d;let f:=bj A B d;have le:#A<=N:=by omega
have hBu':#B<=N:=by omega
have V:n+1<=2^(n/100000):=bc (ym (by norm_num) ld);have W:∀X:l n,#X<=N->#((O X).filter λS=>#S < o)<=2^(444*n/10000):=by
 intro X lk;have Z:((O X).filter λS=>#S < o)⊆((O X).filter λS=>#S<=N/92):=λS hS=>Q ⟨(J hS).1,by have:=(J hS).2;omega⟩
 exact ((qk Z).trans ((oo X lk).trans (oi N))).trans
  (y8 (by omega))
have v:∀(X K:l n),K⊆X->#((O X).filter λS=>Disjoint S K)<=2^(#X-#K):=by
 intro X K ll;have Z:((O X).filter λS=>Disjoint S K)⊆(O (X\K)):=λS hS =>
  q9 λx hx=>qb
   ⟨q8 (J hS).1 hx,qv.mp (J hS).2 hx⟩
 exact (qk Z).trans (by rw[qo,qu ll])
have u:∀(isFull:Bool),#((O A×ˢO B).filter λp =>
 ¬(p.1⊆e)/\¬(p.2⊆f)/\
 (if isFull then ∀a∈p.1,∀y∈p.2,(a,y)∈d else ∀a∈p.1,∀y∈p.2,(a,y)∉d))*
 2^#C<=2^(4875*n/10000):=by
 intro isFull;let F1:=(A\e).biUnion λa =>
  ((O A).filter λX=>#X < o)×ˢ
  ((O B).filter λY=>if isFull then Y⊆B.filter (λy=>(a,y)∈d)
   else Disjoint Y (B.filter λy=>(a,y)∈d))
 let F2:=(B\f).biUnion λy =>
  ((O A).filter λX=>if isFull then X⊆A.filter (λa=>(a,y)∈d)
   else Disjoint X (A.filter λa=>(a,y)∈d))×ˢ
  ((O B).filter λY=>#Y < o)
 have l3:((O A×ˢO B).filter λp =>
  ¬(p.1⊆e)/\¬(p.2⊆f)/\
  (if isFull then ∀a∈p.1,∀y∈p.2,(a,y)∈d else ∀a∈p.1,∀y∈p.2,(a,y)∉d))⊆
  F1∪F2:=by
  intro⟨X,Y⟩ hp;obtain⟨h7,k,j,g⟩:=J hp;have L:X⊆A:=q8 (q6 h7).1;have M:Y⊆B:=q8 (q6 h7).2;have lf:#X < o\/#Y < o:=by
   by_contra hj;push Not at hj;obtain⟨S,h8,hv⟩:=wl hj.1;obtain⟨T,h9,hw⟩:=wl hj.2;cases isFull
   . simp only[j9,↓reduceIte] at g;exact U ⟨S,T,h8.trans L,h9.trans M,hv,hw,yh λa w b hb=>g a (h8 w) b (h9 hb)⟩
   . simp only[↓reduceIte] at g;exact U ⟨S,T,h8.trans L,h9.trans M,hv,hw,yi λa w b hb=>g a (h8 w) b (h9 hb)⟩
  rcases lf with l9|la
  . rw[yu] at k;obtain⟨a,c,F⟩:=k;refine yb (qh ⟨a,qb ⟨L c,F⟩,q7 ⟨Q ⟨q9 L,l9⟩,Q ⟨q9 M,?_⟩⟩⟩);cases isFull
    . simp only[j9,↓reduceIte] at g ⊢;exact qv.mpr λy D hyN=>g a c y D (J hyN).2
    . simp only[↓reduceIte] at g ⊢;intro y D;exact Q ⟨M D,g a c y D⟩
  . rw[yu] at j;obtain⟨y,D,G⟩:=j;refine yc (qh ⟨y,qb ⟨M D,G⟩,q7 ⟨Q ⟨q9 L,?_⟩,Q ⟨q9 M,la⟩⟩⟩);cases isFull
    . simp only[j9,↓reduceIte] at g ⊢;exact qv.mpr λa c haN=>g a c y D (J haN).2
    . simp only[↓reduceIte] at g ⊢;intro a c;exact Q ⟨L c,g a c y D⟩
 have lg:#F1*2^#C<=2^(4874*n/10000):=by
  have h4:#F1<=#(A\e)*(2^(444*n/10000)*2^(#B-#B/4)):=by
   calc #F1<=∑a∈A\e,#((O A).filter λX=>#X < o)*#((O B).filter λY=>if isFull then Y⊆B.filter (λy=>(a,y)∈d)
         else Disjoint Y (B.filter λy=>(a,y)∈d)):=
         qq.trans (qm λ_ _=>by rw[qn])
    _<=∑_a∈A\e,2^(444*n/10000)*2^(#B-#B/4):=by
     apply qm;intro a w;obtain⟨hz,F⟩:=qa w;have H:#B/4 < vt d B a/\vt d B a < #B-#B/4:=by
      by_contra h;push Not at h;by_cases r:vt d B a<=#B/4
      . exact F (Q ⟨hz,yh r⟩)
      . exact F (Q ⟨hz,yi (h (by omega))⟩)
     refine wz (W A le) ?_
     cases isFull
     . simp only[j9,↓reduceIte];exact (v B _ (y9)).trans
        (y8 (by dsimp only[vt] at H;omega))
     . simp only[↓reduceIte];have hsub':((O B).filter λY=>Y⊆B.filter λy=>(a,y)∈d)⊆(O (B.filter λy=>(a,y)∈d)):=λY hY =>
        q9 (J hY).2
       exact (qk hsub').trans (by rw[qo];exact y8 (by dsimp only[vt] at H;omega))
    _=_:=by rw[qp,y7]
  calc #F1*2^#C<=(2^(n/100000)*(2^(444*n/10000)*2^(#B-#B/4)))*2^#C:=by have r:#(A\e)<=n+1:=((zt _)).trans (y4 n);exact yd (h4.trans (yd (r.trans V)))
   _=2^(n/100000+444*n/10000+(#B-#B/4+#C)):=by simp only[yf];ring
   _<=2^(4874*n/10000):=y8 (by omega)
 have lh:#F2*2^#C<=2^(4874*n/10000):=by
  have h5:#F2<=#(B\f)*(2^(#A-#A/4)*2^(444*n/10000)):=by
   calc #F2<=∑y∈B\f,#((O A).filter λX=>if isFull then X⊆A.filter (λa=>(a,y)∈d)
         else Disjoint X (A.filter λa=>(a,y)∈d))*
         #((O B).filter λY=>#Y < o):=
         qq.trans (qm λ_ _=>by rw[qn])
    _<=∑_y∈B\f,2^(#A-#A/4)*2^(444*n/10000):=by
     apply qm;intro y P;obtain⟨l0,G⟩:=qa P;have H:#A/4 < vu d A y/\vu d A y < #A-#A/4:=by
      by_contra h;push Not at h;by_cases r:vu d A y<=#A/4
      . exact G (Q ⟨l0,yh r⟩)
      . exact G (Q ⟨l0,yi (h (by omega))⟩)
     refine wz ?_ (W B hBu');cases isFull
     . simp only[j9,↓reduceIte];exact (v A _ (y9)).trans
        (y8 (by dsimp only[vu] at H;omega))
     . simp only[↓reduceIte];have hsub':((O A).filter λX=>X⊆A.filter λa=>(a,y)∈d)⊆(O (A.filter λa=>(a,y)∈d)):=λX hX =>
        q9 (J hX).2
       exact (qk hsub').trans (by rw[qo];exact y8 (by dsimp only[vu] at H;omega))
    _=_:=by rw[qp,y7]
  calc #F2*2^#C<=(2^(n/100000)*(2^(#A-#A/4)*2^(444*n/10000)))*2^#C:=by have r:#(B\f)<=n+1:=((zt _)).trans (y4 n);exact yd (h5.trans (yd (r.trans V)))
   _=2^(n/100000+(#A-#A/4+#C)+444*n/10000):=by simp only[yf];ring
   _<=2^(4874*n/10000):=y8 (by omega)
 calc _<=(#F1+#F2)*2^#C:=yd ((qk l3).trans (qr _ _))
  _=#F1*2^#C+#F2*2^#C:=add_mul _ _ _
  _<=2^(4874*n/10000)+2^(4874*n/10000):=z0 lg lh
  _=2^(4874*n/10000+1):=by rw[pow_succ];ring
  _<=2^(4875*n/10000):=y8 (by omega)
have l4:∀t:Fin 4,#((O A×ˢO B×ˢO C).filter λq =>
 bq A B C d e f (t,q))<=2^(4875*n/10000):=by
 let hh:=((O A×ˢO B).filter λp =>
  ¬(p.1⊆e)/\¬(p.2⊆f)/\∀a∈p.1,∀y∈p.2,(a,y)∉d)×ˢO C
 have I:#hh<=2^(4875*n/10000):=by rw[qn,qo];simpa only[j9,↓reduceIte] using u false
 have hs:∀t:Fin 4,(t.val=1\/t.val=2)->#((O A×ˢO B×ˢO C).filter λq =>
  bq A B C d e f (t,q))<=2^(4875*n/10000):=by
  intro t ht;refine (qy (λq=>((A\q.1,q.2.1),q.2.2)) ?_ ?_).trans I
  . intro⟨SA,SB,SC⟩ hq;obtain⟨_,i,m,z⟩:=J hq;have hu:t.val≠0:=by omega
    have hk:¬(t.val=0\/t.val=3):=by omega
    have j:¬(SB⊆f):=by simpa only[bm,hu,↓reduceIte] using m
    have k:¬(A\SA⊆e):=λh=>z ⟨m,by simpa only[hk,↓reduceIte] using h⟩
    have g:∀a∈A\SA,∀y∈SB,(a,y)∉d:=by
     intro a w y P hc;rcases i.2.2.2 with ⟨h0,_⟩|⟨_,r⟩|⟨_,R⟩|⟨h3,_⟩
     . exact yj h0 hu
     . exact (qa w).2 (r y P a (qa w).1 hc)
     . exact (qa w).2 (R y P a (qa w).1 hc)
     . exact yj (yi h3) hk
    exact q7 ⟨Q ⟨q7
     ⟨q9 w3,q9 i.2.1⟩,k,j,g⟩,
     q9 i.2.2.1⟩
  . intro⟨hd,he,l1⟩ r ⟨hf,hg,l2⟩ R E;have l5:hd⊆A:=(J r).2.1.1;have l6:hf⊆A:=(J R).2.1.1;simp only[yx] at E;obtain⟨⟨lm,rfl⟩,rfl⟩:=E;have li:hd=hf:=by rw[←Finset.sdiff_sdiff_eq_self l5,←Finset.sdiff_sdiff_eq_self l6,lm]
    subst li;rfl
 intro t;fin_cases t
 ·
  refine (qy (λq=>((q.1,B\q.2.1),q.2.2)) ?_ ?_).trans I
  . intro⟨SA,SB,SC⟩ hq;obtain⟨_,i,m,z⟩:=J hq;have j:¬(B\SB⊆f):=by simpa only[bm,Fin.val_zero,↓reduceIte] using m
    have k:¬(SA⊆e):=λh=>z ⟨m,by simp[h]⟩
    have g:∀a∈SA,∀y∈B\SB,(a,y)∉d:=by
     intro a w y P hc;rcases i.2.2.2 with ⟨_,h0⟩|⟨r,_⟩|⟨R,_⟩|⟨h3,_⟩
     . exact (qa P).2 (h0 a w y (qa P).1 hc)
     . cases r
     . cases R
     . cases h3
    exact q7 ⟨Q ⟨q7
     ⟨q9 i.1,q9 w3⟩,k,j,g⟩,
     q9 i.2.2.1⟩
  . intro⟨hd,he,l1⟩ r ⟨hf,hg,l2⟩ R E;have l7:he⊆B:=(J r).2.1.2.1;have l8:hg⊆B:=(J R).2.1.2.1;simp only[yx] at E;obtain⟨⟨rfl,ln⟩,rfl⟩:=E;have lj:he=hg:=by rw[←Finset.sdiff_sdiff_eq_self l7,←Finset.sdiff_sdiff_eq_self l8,ln]
    subst lj;rfl
 . exact hs _ (yh rfl)
 . exact hs _ (yi rfl)
 ·
   let hl:=((O A×ˢO B).filter λp =>
    ¬(p.1⊆e)/\¬(p.2⊆f)/\∀a∈p.1,∀y∈p.2,(a,y)∈d)×ˢO C
   have hi:#hl<=2^(4875*n/10000):=by rw[qn,qo];simpa only[↓reduceIte] using u true
   refine (qy (λq=>((q.1,q.2.1),q.2.2)) ?_ ?_).trans hi
   . intro⟨SA,SB,SC⟩ hq;obtain⟨_,i,m,z⟩:=J hq;have j:¬(SB⊆f):=by simpa only[bm,OfNat.ofNat_ne_zero,↓reduceIte] using m
     have k:¬(SA⊆e):=λh=>z ⟨m,by simp[h]⟩
     have g:∀a∈SA,∀y∈SB,(a,y)∈d:=by
      intro a w y P;rcases i.2.2.2 with ⟨h0,_⟩|⟨r,_⟩|⟨R,_⟩|⟨_,h3⟩
      . cases h0
      . cases r
      . cases R
      . exact h3 a w y P
     exact q7 ⟨Q ⟨q7
      ⟨q9 i.1,q9 i.2.1⟩,k,j,g⟩,
      q9 i.2.2.1⟩
   . intro⟨hd,he,l1⟩ _ ⟨hf,hg,l2⟩ _ E;simp only[yx] at E;obtain⟨⟨rfl,rfl⟩,rfl⟩:=E;rfl
have h6:((q3×ˢO A×ˢO B×ˢO C).filter λsig =>
 bq A B C d e f sig)⊆
 q3.biUnion λt =>
  ((O A×ˢO B×ˢO C).filter λq =>
   bq A B C d e f (t,q)).image (λq=>(t,q)):=by
 intro⟨t,q⟩ h;obtain⟨lb,hr⟩:=J h;exact qh ⟨t,qw t,qj
  ⟨q,Q ⟨(q6 lb).2,hr⟩,rfl⟩⟩
calc _<=∑t:Fin 4,#(((O A×ˢO B×ˢO C).filter λq =>
      bq A B C d e f (t,q)).image (λq=>(t,q))):=
      (qk h6).trans qq
 _<=∑_t:Fin 4,2^(4875*n/10000):=qm λt _=>j7.trans (l4 t)
 _=4*2^(4875*n/10000):=by rw[qp,wq,wt,y7]
 _=2^(4875*n/10000+2):=by rw[yf];ring
 _<=2^(488*n/1000):=y8 (by omega)}
lemma bs (c:ℕ): 3^c<=2^(8*(c/5+1)):=by{
have d:c<=5*(c/5+1):=by omega
calc 3^c<=3^(5*(c/5+1)):=y8 d
 _=(3^5)^(c/5+1):=by rw[yg]
 _<=(2^8)^(c/5+1):=y1 (by norm_num) _
 _=2^(8*(c/5+1)):=by rw[←yg]}
lemma bt {n:ℕ} {P:Rel n} (f:q4 P) {A B C Z hl hm H I q:l n} (l4:vf P A B C Z) (l6:hl⊆C) (l7:hm⊆C) (hd:H⊆Z) (he:I⊆Z) {τ : Fin n->Fin 4} (hτ1 : ∀z∈H,(gv P A B C z).1=τ z) (hτ2 : ∀z∈I,(gv P A B C z).1=τ z) (D:∀z∈H,¬bm B q (gv P A B C z)) (F:∀z∈I,bm B q (gv P A B C z)): (∀z∈H∪I,∀c∈C,if (τ z).val=1 then P z c=false else P c z=false)/\(∀u∈H,(τ u).val=0\/(τ u).val=3->∀v∈hl∪H.filter (λz=>(τ z).val=1\/(τ z).val=2),P v u=false)/\(∀u∈I,(τ u).val=0->∀v∈hm∪I.filter (λz=>(τ z).val=1\/(τ z).val=2\/(τ z).val=3),P v u=false)/\(∀u∈H,∀v∈I,if (τ v).val=0\/(τ u).val=1\/(τ u).val=2 then P u v=false else P v u=false):=by{
have i:∀z∈Z,
 let T:=gv P A B C z
 (T.1.val=0->(∃a∈A,P z a=true)/\(∀w∈A∪B∪C,P w z=false)/\T.2.2.1=B.filter (λy=>P z y=true))/\
 (T.1.val=1->(∃c∈C,P c z=true)/\(∀w∈A∪B∪C,P z w=false)/\T.2.2.1=B.filter (λy=>P y z=true))/\
 (T.1.val=2->(∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false)/\T.2.2.1=B.filter (λy=>P y z=true))/\
 (T.1.val=3->(∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\(∀w∈B∪C,P w z=false)/\(∀a∈A,P z a=false)/\T.2.2.1=B.filter (λy=>P z y=true)):=by
 intro z hz;have h4:=vh f l4 hz;dsimp only[gv];by_cases c0:(∃a∈A,P z a=true)/\∀w∈A∪B∪C,P w z=false
 . rw[if_pos c0];exact⟨λ_=>⟨c0.1,c0.2,rfl⟩,λh=>by simp at h,λh=>by simp at h,λh=>by simp at h⟩
 . rw[if_neg c0];by_cases c1:(∃c∈C,P c z=true)/\∀w∈A∪B∪C,P z w=false
   . rw[if_pos c1];exact⟨λh=>by simp at h,λ_=>⟨c1.1,c1.2,rfl⟩,λh=>by simp at h,λh=>by simp at h⟩
   . rw[if_neg c1];by_cases c2:(∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false)
     . rw[if_pos c2];exact⟨λh=>by simp at h,λh=>by simp at h,λ_=>⟨c2.1,c2.2.1,c2.2.2.1,c2.2.2.2,rfl⟩,λh=>by simp at h⟩
     . rw[if_neg c2];have c3:(∃a∈A,P a z=true)/\(∃b∈B,P z b=true)/\(∀w∈B∪C,P w z=false)/\(∀a∈A,P z a=false):=by
        rcases h4 with h|h|h|h
        . exact yj h c0
        . exact yj h c1
        . exact yj h c2
        . exact h
       exact⟨λh=>by simp at h,λh=>by simp at h,λh=>by simp at h,λ_=>⟨c3.1,c3.2.1,c3.2.2.1,c3.2.2.2,rfl⟩⟩
have hτ_all : ∀z∈H∪I,(gv P A B C z).1=τ z:=λz hz =>
 (qc hz).elim (hτ1 z) (hτ2 z)
have hn:∀z∈H∪I,z∈Z:=λz hz =>
 (qc hz).elim (λh=>hd h) (λh=>he h)
refine⟨?_,?_,?_,?_⟩
. intro z hz c E;have hf:=i z (hn z hz);have d:=yk Fin.val (hτ_all z hz);have lf:=(τ z).isLt;split_ifs with h1
  . exact (hf.2.1 (d.trans h1)).2.1 c (yc E)
  . by_cases h0:(τ z).val=0
    . exact (hf.1 (d.trans h0)).2.1 c (yc E)
    . by_cases h2:(τ z).val=2
      . exact (hf.2.2.1 (d.trans h2)).2.2.2.1 c E
      . have h3:(τ z).val=3:=by omega
        exact (hf.2.2.2 (d.trans h3)).2.2.1 c (yc E)
. intro u R o v Y;have m:=i u (hd R);have htu':=yk Fin.val (hτ1 u R);have N:∀w∈B∪C,P w u=false:=by
   rcases o with h0|h3
   . intro w hw;exact (m.1 (htu'.trans h0)).2.1 w
      ((qc hw).elim (λhb=>yb (yc hb))
       (λE=>yc E))
   . exact (m.2.2.2 (htu'.trans h3)).2.2.1
  rcases qc Y with hr|hs
  . exact N v (yc (l6 hr))
  . obtain⟨ht,d⟩:=J hs;have j:=i v (hd ht);have htv':=yk Fin.val (hτ1 v ht);apply y6.mpr;intro G;rcases d with h1|h2
    . obtain⟨c,E,t⟩:=(j.2.1 (htv'.trans h1)).1;have r:=f.1.2 c v u t G;rw[N c (yc E)] at r;exact y5 r
    . obtain⟨y,S,k⟩:=(j.2.2.1 (htv'.trans h2)).1;have x:=f.1.2 y v u k G;rw[N y (yb S)] at x;exact y5 x
. intro u R o v Y;have m:=i u (he R);have htu':=(yk Fin.val (hτ2 u R)).trans o;have K:∀w∈A∪B∪C,P w u=false:=(m.1 htu').2.1;rcases qc Y with hr|hs
  . exact K v (yc (l7 hr))
  . obtain⟨l0,d⟩:=J hs;have j:=i v (he l0);have htv':=yk Fin.val (hτ2 v l0);apply y6.mpr;intro G;rcases d with h1|h2|h3
    . obtain⟨c,E,t⟩:=(j.2.1 (htv'.trans h1)).1;have r:=f.1.2 c v u t G;rw[K c (yc E)] at r;exact y5 r
    . obtain⟨y,S,k⟩:=(j.2.2.1 (htv'.trans h2)).1;have x:=f.1.2 y v u k G;rw[K y (yb (yc S))] at x;exact y5 x
    . obtain⟨a,ha,h5⟩:=(j.2.2.2 (htv'.trans h3)).1;have U:=f.1.2 a v u h5 G;rw[K a (yb (yb ha))] at U;exact y5 U
. intro u R v Y;have m:=i u (hd R);have j:=i v (he Y);have o:=yk Fin.val (hτ1 u R);have d:=yk Fin.val (hτ2 v Y);have lc:=(τ u).isLt;have ld:=(τ v).isLt;split_ifs with hcond
  . apply y6.mpr;intro L;rcases hcond with hq|hi|hj
    . by_cases hg:(τ u).val=0
      ·
       have g:¬(B\(gv P A B C u).2.2.1⊆q):=by
        have:=D u R;dsimp only[bm] at this
        rw[if_pos (o.trans hg)] at this;exact this
       have M:B\(gv P A B C v).2.2.1⊆q:=by
        have:=F v Y;dsimp only[bm] at this
        rw[if_pos (d.trans hq)] at this;exact this
       rw[yu] at g;obtain⟨y,l2,p⟩:=g;obtain⟨l3,hk⟩:=qa l2;have hh:y∈(gv P A B C v).2.2.1:=by by_contra l8;exact p (M (qb ⟨l3,l8⟩))
       rw[(j.1 (d.trans hq)).2.2] at hh;have l9:=f.1.2 u v y L (J hh).2;exact hk (by rw[(m.1 (o.trans hg)).2.2];exact Q ⟨l3,l9⟩)
      . have h6:=(j.1 (d.trans hq)).2.1;by_cases hu1':(τ u).val=1
        . obtain⟨c,E,r⟩:=(m.2.1 (o.trans hu1')).1;have t:=f.1.2 c u v r L;rw[h6 c (yc E)] at t;exact y5 t
        . by_cases hu2':(τ u).val=2
          . obtain⟨y,S,x⟩:=(m.2.2.1 (o.trans hu2')).1;have k:=f.1.2 y u v x L;rw[h6 y (yb (yc S))] at k;exact y5 k
          . have h8:(τ u).val=3:=by omega
            obtain⟨a,ha,U⟩:=(m.2.2.2 (o.trans h8)).1;have h5:=f.1.2 a u v U L;rw[h6 a (yb (yb ha))] at h5;exact y5 h5
    ·
      by_cases hv0':(τ v).val=0
      . obtain⟨c,E,r⟩:=(m.2.1 (o.trans hi)).1;have t:=f.1.2 c u v r L;rw[(j.1 (d.trans hv0')).2.1 c (yc E)] at t;exact y5 t
      . by_cases V:(τ v).val=1
        . have g:¬((gv P A B C u).2.2.1⊆q):=by
           have:=D u R;dsimp only[bm] at this
           rw[if_neg (by omega)] at this;exact this
          have M:(gv P A B C v).2.2.1⊆q:=by
           have:=F v Y;dsimp only[bm] at this
           rw[if_neg (by omega)] at this;exact this
          rw[yu] at g;obtain⟨y,e,p⟩:=g;rw[(m.2.1 (o.trans hi)).2.2] at e;have k:=f.1.2 y u v (J e).2 L;exact p (M (by rw[(j.2.1 (d.trans V)).2.2];exact Q ⟨(J e).1,k⟩))
        . by_cases W:(τ v).val=2
          . obtain⟨c,E,r⟩:=(m.2.1 (o.trans hi)).1;have t:=f.1.2 c u v r L;rw[(j.2.2.1 (d.trans W)).2.2.2.1 c E] at t;exact y5 t
          . have X:(τ v).val=3:=by omega
            obtain⟨c,E,r⟩:=(m.2.1 (o.trans hi)).1;have t:=f.1.2 c u v r L;rw[(j.2.2.2 (d.trans X)).2.2.1 c (yc E)] at t;exact y5 t
    ·
      by_cases hv0':(τ v).val=0
      . obtain⟨y,S,x⟩:=(m.2.2.1 (o.trans hj)).1;have k:=f.1.2 y u v x L;rw[(j.1 (d.trans hv0')).2.1 y (yb (yc S))] at k;exact y5 k
      . by_cases V:(τ v).val=1
        . have g:¬((gv P A B C u).2.2.1⊆q):=by
           have:=D u R;dsimp only[bm] at this;rw[if_neg (by omega)] at this;exact this
          have M:(gv P A B C v).2.2.1⊆q:=by
           have:=F v Y;dsimp only[bm] at this;rw[if_neg (by omega)] at this;exact this
          rw[yu] at g;obtain⟨y,e,p⟩:=g;rw[(m.2.2.1 (o.trans hj)).2.2.2.2] at e;have k:=f.1.2 y u v (J e).2 L;exact p (M (by rw[(j.2.1 (d.trans V)).2.2];exact Q ⟨(J e).1,k⟩))
        . by_cases W:(τ v).val=2
          . have g:¬((gv P A B C u).2.2.1⊆q):=by
             have:=D u R;dsimp only[bm] at this;rw[if_neg (by omega)] at this;exact this
            have M:(gv P A B C v).2.2.1⊆q:=by
             have:=F v Y;dsimp only[bm] at this;rw[if_neg (by omega)] at this;exact this
            rw[yu] at g;obtain⟨y,e,p⟩:=g;rw[(m.2.2.1 (o.trans hj)).2.2.2.2] at e;have k:=f.1.2 y u v (J e).2 L;exact p (M (by rw[(j.2.2.1 (d.trans W)).2.2.2.2];exact Q ⟨(J e).1,k⟩))
          . have X:(τ v).val=3:=by omega
            obtain⟨y,S,x⟩:=(m.2.2.1 (o.trans hj)).1;have k:=f.1.2 y u v x L;rw[(j.2.2.2 (d.trans X)).2.2.1 y (yb S)] at k;exact y5 k
  ·
    push Not at hcond;apply y6.mpr;intro G;by_cases hg:(τ u).val=0
    . have h7:=(m.1 (o.trans hg)).2.1;by_cases V:(τ v).val=1
      . obtain⟨c,E,t⟩:=(j.2.1 (d.trans V)).1;have r:=f.1.2 c v u t G;rw[h7 c (yc E)] at r;exact y5 r
      . by_cases W:(τ v).val=2
        . obtain⟨y,S,k⟩:=(j.2.2.1 (d.trans W)).1;have x:=f.1.2 y v u k G;rw[h7 y (yb (yc S))] at x;exact y5 x
        . have X:(τ v).val=3:=by omega
          obtain⟨a,ha,h5⟩:=(j.2.2.2 (d.trans X)).1;have U:=f.1.2 a v u h5 G;rw[h7 a (yb (yb ha))] at U;exact y5 U
    . have h8:(τ u).val=3:=by omega
      by_cases V:(τ v).val=1
      . obtain⟨c,E,t⟩:=(j.2.1 (d.trans V)).1;have r:=f.1.2 c v u t G;rw[(m.2.2.2 (o.trans h8)).2.2.1 c (yc E)] at r;exact y5 r
      . by_cases W:(τ v).val=2
        . obtain⟨y,S,k⟩:=(j.2.2.1 (d.trans W)).1;have x:=f.1.2 y v u k G;rw[(m.2.2.2 (o.trans h8)).2.2.1 y (yb S)] at x;exact y5 x
        . have X:(τ v).val=3:=by omega
          have g:¬((gv P A B C u).2.2.1⊆q):=by
           have:=D u R;dsimp only[bm] at this;rw[if_neg (by omega)] at this;exact this
          have M:(gv P A B C v).2.2.1⊆q:=by
           have:=F v Y;dsimp only[bm] at this;rw[if_neg (by omega)] at this;exact this
          rw[yu] at g;obtain⟨y,e,p⟩:=g;rw[(m.2.2.2 (o.trans h8)).2.2.2.2] at e;have la:=f.1.2 v u y G (J e).2;exact p (M (by rw[(j.2.2.2 (d.trans X)).2.2.2.2];exact Q ⟨(J e).1,la⟩))}
lemma bu {n:ℕ} {P:Rel n} {A B C:l n} {z:Fin n} {t:Fin 4} (e:(gv P A B C z).1=t): (gv P A B C z).2.1=(if t.val=0 then A.filter λa=>P z a=true else A.filter λa=>P a z=true)/\(gv P A B C z).2.2.1=(if t.val=0\/t.val=3 then B.filter λy=>P z y=true else B.filter λy=>P y z=true)/\(gv P A B C z).2.2.2=(if t.val=1 then C.filter λc=>P c z=true else C.filter λc=>P z c=true):=by{
have d:=yk Fin.val e;dsimp only[gv] at d ⊢;by_cases c0:(∃a∈A,P z a=true)/\∀w∈A∪B∪C,P w z=false
. rw[if_pos c0] at d ⊢;simp only at d;refine⟨by rw[if_pos d.symm],by rw[if_pos (yh d.symm)],by rw[if_neg (by omega)]⟩
. rw[if_neg c0] at d ⊢;by_cases c1:(∃c∈C,P c z=true)/\∀w∈A∪B∪C,P z w=false
  . rw[if_pos c1] at d ⊢;simp only at d;refine⟨by rw[if_neg (by omega)],by rw[if_neg (by omega)],by rw[if_pos d.symm]⟩
  . rw[if_neg c1] at d ⊢;by_cases c2:(∃b∈B,P b z=true)/\(∃c∈C,P z c=true)/\(∀w∈A∪B,P z w=false)/\(∀c∈C,P c z=false)
    . rw[if_pos c2] at d ⊢;simp only at d;refine⟨by rw[if_neg (by omega)],by rw[if_neg (by omega)],by rw[if_neg (by omega)]⟩
    . rw[if_neg c2] at d ⊢;simp only at d;refine⟨by rw[if_neg (by omega)],by rw[if_pos (yi d.symm)],by rw[if_neg (by omega)]⟩}
lemma bv {n:ℕ} {d f:Rel n} {Ci Zi Up Down:l n} {Mi:q0 n} {τ : Fin n->Fin 4} (F:Ci∪Zi=Up∪Down) (U:∀u∈Ci,∀v∈Ci,d u v=true->u=v) (V:∀u∈Ci,∀v∈Ci,f u v=true->u=v) (G:∀z∈Zi,∀c∈Ci,if (τ z).val=1 then d z c=false else d c z=false) (H:∀z∈Zi,∀c∈Ci,if (τ z).val=1 then f z c=false else f c z=false) (W:∀v∈Up,∀u∈Down,d u v=false) (X:∀v∈Up,∀u∈Down,f u v=false) (S:∀u∈Ci∪Zi,∀v∈Ci∪Zi,u≠v->((u∈Up/\v∈Up/\d u v=true)\/(u∈Down/\v∈Down/\d u v=true)\/(u∈Up/\v∈Down/\d u v=false))->(∃p∈Mi,u=p.1\/u=p.2)\/(∃p∈Mi,v=p.1\/v=p.2)) (T:∀u∈Ci∪Zi,∀v∈Ci∪Zi,u≠v->((u∈Up/\v∈Up/\f u v=true)\/(u∈Down/\v∈Down/\f u v=true)\/(u∈Up/\v∈Down/\f u v=false))->(∃p∈Mi,u=p.1\/u=p.2)\/(∃p∈Mi,v=p.1\/v=p.2)) (I:(λe : {e:Fin n × Fin n // e∈((Mi.image Prod.fst∪Mi.image Prod.snd)∩Zi)×ˢCi} =>
 if (τ e.1.1).val=1 then d e.1.2 e.1.1 else d e.1.1 e.1.2)=
 (λe : {e:Fin n × Fin n // e∈((Mi.image Prod.fst∪Mi.image Prod.snd)∩Zi)×ˢCi} =>
 if (τ e.1.1).val=1 then f e.1.2 e.1.1 else f e.1.1 e.1.2))
 (K:(λe : {e:Fin n × Fin n // e∈((Mi.image Prod.fst∪Mi.image Prod.snd)∩Ci)×ˢZi} =>
  if (τ e.1.2).val=1 then d e.1.1 e.1.2 else d e.1.2 e.1.1)=
  (λe : {e:Fin n × Fin n // e∈((Mi.image Prod.fst∪Mi.image Prod.snd)∩Ci)×ˢZi} =>
  if (τ e.1.2).val=1 then f e.1.1 e.1.2 else f e.1.2 e.1.1))
 (Y:(λe : {e:Fin n × Fin n // e∈((((Mi.image Prod.fst∪Mi.image Prod.snd)∩Zi)×ˢZi)∪(Zi×ˢ((Mi.image Prod.fst∪Mi.image Prod.snd)∩Zi)))}=>d e.1.1 e.1.2)=(λe=>f e.1.1 e.1.2)):
 ∀u∈Ci∪Zi,∀v∈Ci∪Zi,u≠v->d u v=f u v:=by{
let Vi:=Mi.image Prod.fst∪Mi.image Prod.snd;intro u M v N w;by_cases m:u∈Ci/\v∈Ci
. rw[y6.mpr λh=>w (U u m.1 v m.2 h),
   y6.mpr λh=>w (V u m.1 v m.2 h)]
. by_cases L:u∈Vi\/v∈Vi
  . rcases qc M with o|g<;>rcases qc N with q|i
    . exact yj ⟨o,q⟩ m
    . have h1':=G v i u o;have h2':=H v i u o;by_cases r:(τ v).val=1
      . rcases L with P|R
        . have h:=yl K ⟨(u,v),q7 ⟨ws.mpr ⟨P,o⟩,i⟩⟩;simpa only[r,↓reduceIte] using h
        . have h:=yl I ⟨(v,u),q7 ⟨ws.mpr ⟨R,i⟩,o⟩⟩;simpa only[r,↓reduceIte] using h
      . simp only[r,↓reduceIte] at h1' h2';rw[h1',h2']
    . have h1':=G u g v q;have h2':=H u g v q;by_cases r:(τ u).val=1
      . simp only[r,↓reduceIte] at h1' h2';rw[h1',h2']
      . rcases L with P|R
        . have h:=yl I ⟨(u,v),q7 ⟨ws.mpr ⟨P,g⟩,q⟩⟩;simpa only[r,↓reduceIte] using h
        . have h:=yl K ⟨(v,u),q7 ⟨ws.mpr ⟨R,q⟩,g⟩⟩;simpa only[r,↓reduceIte] using h
    . exact yl Y ⟨(u,v),L.elim
       (λh=>yb (q7 ⟨ws.mpr ⟨h,g⟩,i⟩))
       (λh=>yc (q7 ⟨g,ws.mpr ⟨h,i⟩⟩))⟩
  . have t:∀{x y},(∃p∈Mi,x=p.1\/x=p.2)\/(∃p∈Mi,y=p.1\/y=p.2)->x∈Vi\/y∈Vi:=by
     rintro x y (⟨p,hp,rfl|rfl⟩|⟨p,hp,rfl|rfl⟩)
     . exact yh (yb (ze Prod.fst hp))
     . exact yh (yc (ze Prod.snd hp))
     . exact yi (yb (ze Prod.fst hp))
     . exact yi (yc (ze Prod.snd hp))
    have j:=λhan=>L (t (S u M v N w han));have k:=λhan=>L (t (T u M v N w han));rw[F] at M N;rcases qc M with a|b<;>rcases qc N with D|E
    . rw[y6.mpr λh=>j (yh ⟨a,D,h⟩),
       y6.mpr λh=>k (yh ⟨a,D,h⟩)]
    . cases h1':d u v<;>cases h2':f u v
      . rfl
      . exact yj (yi (yi ⟨a,E,h1'⟩)) j
      . exact yj (yi (yi ⟨a,E,h2'⟩)) k
      . rfl
    . rw[W v D u b,X v D u b]
    . rw[y6.mpr λh=>j (yi (yh ⟨b,E,h⟩)),
       y6.mpr λh=>k (yi (yh ⟨b,E,h⟩))]}
open Classical in
def bw {n:ℕ} (P:Rel n) (A B C₁ C₂ C₀ Z₀ Z₁ Z₂:l n) (G_AB:q0 n) (τ : Fin n->Fin 4):Prop:=
 let C:=C₁∪C₂∪C₀;let A_bad:=gj A B G_AB;let B_bad:=bj A B G_AB
 (∀c∈C₂,(B.filter λy=>P y c=true)⊆B_bad)/\
 (∀c∈C₁,¬((B.filter λy=>P y c=true)⊆B_bad)/\(A.filter λa=>P a c=false)⊆A_bad)/\
 (∀c∈C₀,¬((B.filter λy=>P y c=true)⊆B_bad)/\¬((A.filter λa=>P a c=false)⊆A_bad))/\
 (∀z∈Z₂,bm B B_bad (gv P A B C z)/\(gv P A B C z).1=τ z)/\
 (∀z∈Z₁,bn A B A_bad B_bad (gv P A B C z)/\(gv P A B C z).1=τ z)/\
 (∀z∈Z₀,bq A B C G_AB A_bad B_bad (gv P A B C z))
inductive _zS198|mk
open Classical in
lemma bx {n:ℕ} (hn7:10^7<=n) {A B k m t r d g:l n} {he:q0 n} {τ : Fin n->Fin 4} (_hC12:Disjoint k m) (_hC10:Disjoint k t) (_hC20:Disjoint m t) (_hZ12:Disjoint d g) (_hZ10:Disjoint d r) (_hZ20:Disjoint g r) (hCZ:Disjoint (k∪m∪t) (r∪d∪g)) (h80:435*n/1000 < #A) (hBl:49*n/100<=#B) (hBu:#B<=51*n/100) (h15:#A+#B+#(k∪m∪t)<=n) (ao:¬g8 A B he (55*n/10000)) {i j:q0 n} (hM1:ry (λ_ _=>True) (k∪d) i) (hM2:ry (λ_ _=>True) (m∪g) j):
 let C:=k∪m∪t;let Z:=r∪d∪g
 let b:=k∪d;let D:=m∪g
 let o:=d.filter λz=>(τ z).val=0\/(τ z).val=3
 let F:=k∪d.filter (λz=>(τ z).val=1\/(τ z).val=2)
 let q:=g.filter λz=>(τ z).val=0
 let G:=m∪g.filter (λz=>(τ z).val=1\/(τ z).val=2\/(τ z).val=3)
 let h4:=gj A B he;let h5:=bj A B he
 let anom1 (P:Rel n) (u v:Fin n):Prop:=
  (u∈o/\v∈o/\P u v=true)\/(u∈F/\v∈F/\P u v=true)\/(u∈o/\v∈F/\P u v=false)
 let anom2 (P:Rel n) (u v:Fin n):Prop:=
  (u∈q/\v∈q/\P u v=true)\/(u∈G/\v∈G/\P u v=true)\/(u∈q/\v∈G/\P u v=false);
 #((q1 n).filter λP =>
  q4 P/\vf P A B C Z/\g1 P A B=he/\
  bw P A B k m t r d g he τ/\
  (∀p∈i,anom1 P p.1 p.2)/\
  (∀u∈b,∀v∈b,u≠v->anom1 P u v->(∃p∈i,u=p.1\/u=p.2)\/(∃p∈i,v=p.1\/v=p.2))/\
  (∀p∈j,anom2 P p.1 p.2)/\
  (∀u∈D,∀v∈D,u≠v->anom2 P u v->(∃p∈j,u=p.1\/u=p.2)\/(∃p∈j,v=p.1\/v=p.2)))<=
  (3^(#i*#B)*2^((#b-2*#i)*#B)*2^(2*#i*#k+6*#i*#d))*
  (3^(#j*#A)*2^((#D-2*#j)*#A)*2^(2*#j*#m+6*#j*#g))*
  2^(#d*#m+#g*#k+#d*#g +#t*(431*n/1000)+2*#t*#Z +#r*(488*n/1000)+2*#r*#Z +#b*#h4+#D*#h5):=by{
classical
intro C Z b D o F q G h4 h5 anom1 anom2;let Fib:=(q1 n).filter λP =>
 q4 P/\vf P A B C Z/\g1 P A B=he/\
 bw P A B k m t r d g he τ/\
 (∀p∈i,anom1 P p.1 p.2)/\
 (∀u∈b,∀v∈b,u≠v->anom1 P u v->(∃p∈i,u=p.1\/u=p.2)\/(∃p∈i,v=p.1\/v=p.2))/\
 (∀p∈j,anom2 P p.1 p.2)/\
 (∀u∈D,∀v∈D,u≠v->anom2 P u v->(∃p∈j,u=p.1\/u=p.2)\/(∃p∈j,v=p.1\/v=p.2))
have L:k⊆C:=wm.trans wm;have M:m⊆C:=wn.trans wm;have h103:t⊆C:=wn;have h104:r⊆Z:=wm.trans wm;have h9:d⊆Z:=wn.trans wm;have hb:g⊆Z:=wn;have a8:Disjoint k d:=Disjoint.mono L h9 hCZ;have a9:Disjoint m g:=Disjoint.mono M hb hCZ;have U:Disjoint o F:=by
 rw[qv];intro x lc ld;obtain⟨h85,htu⟩:=J lc;rcases qc ld with h86|h56
 . exact qv.mp a8 h86 h85
 . have hg:=(J h56).2;omega
have V:Disjoint q G:=by
 rw[qv];intro x lc ld;obtain⟨h87,htu⟩:=J lc;rcases qc ld with h88|h57
 . exact qv.mp a9 h88 h87
 . have hg:=(J h57).2;omega
have h23:b=o∪F:=by
 ext x;simp only[b,o,F,wf,wa];constructor
 . intro h;rcases h with hC|hZ
   . exact yi (yh hC)
   . have hlt:=(τ x).isLt;by_cases h03:(τ x).val=0\/(τ x).val=3
     . exact yh ⟨hZ,h03⟩
     . exact yi (yi ⟨hZ,by omega⟩)
 . rintro (⟨hZ,_⟩|hC|⟨hZ,_⟩)
   . exact yi hZ
   . exact yh hC
   . exact yi hZ
have h24:D=q∪G:=by
 ext x;simp only[D,q,G,wf,wa];constructor
 . intro h;rcases h with hC|hZ
   . exact yi (yh hC)
   . have hlt:=(τ x).isLt;by_cases h0:(τ x).val=0
     . exact yh ⟨hZ,h0⟩
     . exact yi (yi ⟨hZ,by omega⟩)
 . rintro (⟨hZ,_⟩|hC|⟨hZ,_⟩)
   . exact yi hZ
   . exact yh hC
   . exact yi hZ
let ll (p:Fin n × Fin n):Fin 3:=
 if p.1∈o/\p.2∈o then ⟨1,by omega⟩
 else if p.1∈F/\p.2∈F then ⟨0,by omega⟩
 else ⟨2,by omega⟩
let lm (p:Fin n × Fin n):Fin 3:=
 if p.1∈q/\p.2∈q then ⟨1,by omega⟩
 else if p.1∈G/\p.2∈G then ⟨0,by omega⟩
 else ⟨2,by omega⟩
let aa:=(wu λ_ : {u:Fin n // u∈b}=>(O B)).filter λf =>
 ∀p∈i,∀(l3:p.1∈b) (l4:p.2∈b),(ll p=⟨0,by omega⟩->f ⟨p.1,l3⟩⊆f ⟨p.2,l4⟩)/\(ll p=⟨1,by omega⟩->f ⟨p.2,l4⟩⊆f ⟨p.1,l3⟩)/\(ll p=⟨2,by omega⟩->Disjoint (f ⟨p.1,l3⟩) (f ⟨p.2,l4⟩))
let ab:=(wu λ_ : {u:Fin n // u∈D}=>(O A)).filter λf =>
 ∀p∈j,∀(l3:p.1∈D) (l4:p.2∈D),(lm p=⟨0,by omega⟩->f ⟨p.1,l3⟩⊆f ⟨p.2,l4⟩)/\(lm p=⟨1,by omega⟩->f ⟨p.2,l4⟩⊆f ⟨p.1,l3⟩)/\(lm p=⟨2,by omega⟩->Disjoint (f ⟨p.1,l3⟩) (f ⟨p.2,l4⟩))
let lh:=wu λ_ : {u:Fin n // u∈b}=>(O h4);let li:=wu λ_ : {u:Fin n // u∈D}=>(O h5);let ap:=(vj A B he).filter λp=>¬(p.2⊆h5)/\¬(p.1⊆h4);let lj:=wu λ_ : {c:Fin n // c∈t}=>ap;let aq:=(q3×ˢO A×ˢO B×ˢO C).filter λsig =>
 bq A B C he h4 h5 sig
let lk:=wu λ_ : {z:Fin n // z∈r}=>aq;let au:=i.image Prod.fst∪i.image Prod.snd;let hs:=au∩d;let ac:=au∩k;let ad:=(hs×ˢd)∪(d×ˢhs);let av:=j.image Prod.fst∪j.image Prod.snd;let hw:=av∩g;let ae:=av∩m;let af:=(hw×ˢg)∪(g×ˢhw);let ag:=(t×ˢZ)∪(Z×ˢt);let ah:=(r×ˢZ)∪(Z×ˢr);let aw:Finset ({e:Fin n × Fin n // e∈hs×ˢk}->Bool):=yo;let ax:Finset ({e:Fin n × Fin n // e∈ac×ˢd}->Bool):=yo;let ay:Finset ({e:Fin n × Fin n // e∈ad}->Bool):=yo;let az:Finset ({e:Fin n × Fin n // e∈hw×ˢm}->Bool):=yo;let b0:Finset ({e:Fin n × Fin n // e∈ae×ˢg}->Bool):=yo;let b1:Finset ({e:Fin n × Fin n // e∈af}->Bool):=yo;let ai:Finset ({e:Fin n × Fin n // e∈d×ˢm}->Bool):=yo;let aj:Finset ({e:Fin n × Fin n // e∈g×ˢk}->Bool):=yo;let ak:Finset ({e:Fin n × Fin n // e∈d×ˢg}->Bool):=yo;let b2:Finset ({e:Fin n × Fin n // e∈ag}->Bool):=yo;let b3:Finset ({e:Fin n × Fin n // e∈ah}->Bool):=yo;let φ (P:Rel n):=
 ((λu : {u:Fin n // u∈b}=>if u.1∈o then B.filter (λy=>P u.1 y=true) else B.filter (λy=>P y u.1=true),λu : {u:Fin n // u∈D}=>if u.1∈q then A.filter (λa=>P u.1 a=true) else A.filter (λa=>P a u.1=true)),((λu : {u:Fin n // u∈b} =>
  if u.1∈k then A.filter (λa=>P a u.1=false)
  else if u.1∈o then (gv P A B C u.1).2.1
  else A\(gv P A B C u.1).2.1,
  λu : {u:Fin n // u∈D} =>
   if u.1∈m then B.filter (λy=>P y u.1=true)
   else if u.1∈q then B\(gv P A B C u.1).2.2.1
   else (gv P A B C u.1).2.2.1),
  ((λc : {c:Fin n // c∈t}=>(A.filter (λa=>P a c.1=false),B.filter (λy=>P y c.1=true)),λz : {z:Fin n // z∈r}=>gv P A B C z.1),(((λe : {e:Fin n × Fin n // e∈hs×ˢk}=>if (τ e.1.1).val=1 then P e.1.2 e.1.1 else P e.1.1 e.1.2,λe : {e:Fin n × Fin n // e∈ac×ˢd}=>if (τ e.1.2).val=1 then P e.1.1 e.1.2 else P e.1.2 e.1.1),(λe : {e:Fin n × Fin n // e∈ad}=>P e.1.1 e.1.2,λe : {e:Fin n × Fin n // e∈hw×ˢm}=>if (τ e.1.1).val=1 then P e.1.2 e.1.1 else P e.1.1 e.1.2)),((λe : {e:Fin n × Fin n // e∈ae×ˢg}=>if (τ e.1.2).val=1 then P e.1.1 e.1.2 else P e.1.2 e.1.1,λe : {e:Fin n × Fin n // e∈af}=>P e.1.1 e.1.2),((λe : {e:Fin n × Fin n // e∈d×ˢm}=>if (τ e.1.1).val=1 then P e.1.2 e.1.1 else P e.1.1 e.1.2,λe : {e:Fin n × Fin n // e∈g×ˢk}=>if (τ e.1.1).val=1 then P e.1.2 e.1.1 else P e.1.1 e.1.2),(λe : {e:Fin n × Fin n // e∈d×ˢg} =>
   if (τ e.1.2).val=0\/(τ e.1.1).val=1\/(τ e.1.1).val=2 then P e.1.2 e.1.1 else P e.1.1 e.1.2,
   (λe : {e:Fin n × Fin n // e∈ag}=>P e.1.1 e.1.2,λe : {e:Fin n × Fin n // e∈ah}=>P e.1.1 e.1.2))))))))
let ln:=(aa×ˢab)×ˢ((lh×ˢli)×ˢ((lj×ˢlk)×ˢ
 (((aw×ˢax)×ˢ(ay×ˢaz))×ˢ((b0×ˢb1)×ˢ((ai×ˢaj)×ˢ(ak×ˢ(b2×ˢb3)))))))
have h49:∀P∈Fib,φ P∈ln:=by
 intro P hP;obtain⟨_,ly,habs,h89,⟨h90,h91,h92,h34,h35,h93⟩,h94,_,h95,_⟩:=J hP;refine q7 ⟨q7 ⟨?_,?_⟩,q7 ⟨q7 ⟨?_,?_⟩,q7 ⟨q7 ⟨?_,?_⟩,q7 ⟨q7 ⟨q7 ⟨ya,ya⟩,q7 ⟨ya,ya⟩⟩,q7 ⟨q7 ⟨ya,ya⟩,q7 ⟨q7 ⟨ya,ya⟩,q7 ⟨ya,q7 ⟨ya,ya⟩⟩⟩⟩⟩⟩⟩⟩
 ·
  refine Q ⟨wv.mpr λ⟨u,_⟩=>by
   dsimp only[φ];split_ifs<;>exact q9 (y9),?_⟩
  intro p hp l3 l4;have lo:=h94 p hp;dsimp only[ll,φ];by_cases h6:p.1∈o/\p.2∈o
  . rw[if_pos h6];refine⟨λh=>by injection h with h';omega,λ_=>?_,λh=>by injection h with h';omega⟩
    rw[if_pos h6.1,if_pos h6.2];have lp:P p.1 p.2=true:=by
     rcases lo with ⟨_,_,h⟩|⟨hd,_,_⟩|⟨_,hd,_⟩
     . exact h
     . exact yj h6.1 (zp.mp U hd)
     . exact yj h6.2 (zp.mp U hd)
    intro y hy;obtain⟨hk,h2y⟩:=J hy;exact Q ⟨hk,ly.1.2 p.1 p.2 y lp h2y⟩
  . rw[if_neg h6];by_cases hh:p.1∈F/\p.2∈F
    . rw[if_pos hh];refine⟨λ_=>?_,λh=>by injection h with h';omega,λh=>by injection h with h';omega⟩
      have lq:p.1∉o:=zp.mp U hh.1;have lr:p.2∉o:=zp.mp U hh.2;rw[if_neg lq,if_neg lr];have lp:P p.1 p.2=true:=by
       rcases lo with ⟨N,_,_⟩|⟨_,_,h⟩|⟨N,_,_⟩
       . exact yj N lq
       . exact h
       . exact yj N lq
      intro y hy;obtain⟨hk,h8⟩:=J hy;exact Q ⟨hk,ly.1.2 y p.1 p.2 h8 lp⟩
    . rw[if_neg hh];refine⟨λh=>by injection h with h';omega,λh=>by injection h with h';omega,λ_=>?_⟩
      have ls:p.1∈o/\p.2∈F/\P p.1 p.2=false:=by
       rcases lo with h|h|h
       . exact yj ⟨h.1,h.2.1⟩ h6
       . exact yj ⟨h.1,h.2.1⟩ hh
       . exact h
      have lr:p.2∉o:=zp.mp U ls.2.1;rw[if_pos ls.1,if_neg lr,qv];intro y h8 hf;have ht:=ly.1.2 p.1 y p.2 (J h8).2 (J hf).2;rw[ls.2.2] at ht;exact y5 ht
 ·
  refine Q ⟨wv.mpr λ⟨u,_⟩=>by
   dsimp only[φ];split_ifs<;>exact q9 (y9),?_⟩
  intro p hp l3 l4;have lo:=h95 p hp;dsimp only[lm,φ];by_cases h6:p.1∈q/\p.2∈q
  . rw[if_pos h6];refine⟨λh=>by injection h with h';omega,λ_=>?_,λh=>by injection h with h';omega⟩
    rw[if_pos h6.1,if_pos h6.2];have lp:P p.1 p.2=true:=by
     rcases lo with ⟨_,_,h⟩|⟨hd,_,_⟩|⟨_,hd,_⟩
     . exact h
     . exact yj h6.1 (zp.mp V hd)
     . exact yj h6.2 (zp.mp V hd)
    intro a ha;obtain⟨haA,h2a⟩:=J ha;exact Q ⟨haA,ly.1.2 p.1 p.2 a lp h2a⟩
  . rw[if_neg h6];by_cases hh:p.1∈G/\p.2∈G
    . rw[if_pos hh];refine⟨λ_=>?_,λh=>by injection h with h';omega,λh=>by injection h with h';omega⟩
      have lq:p.1∉q:=zp.mp V hh.1;have lr:p.2∉q:=zp.mp V hh.2;rw[if_neg lq,if_neg lr];have lp:P p.1 p.2=true:=by
       rcases lo with ⟨N,_,_⟩|⟨_,_,h⟩|⟨N,_,_⟩
       . exact yj N lq
       . exact h
       . exact yj N lq
      intro a ha;obtain⟨haA,ha1⟩:=J ha;exact Q ⟨haA,ly.1.2 a p.1 p.2 ha1 lp⟩
    . rw[if_neg hh];refine⟨λh=>by injection h with h';omega,λh=>by injection h with h';omega,λ_=>?_⟩
      have ls:p.1∈q/\p.2∈G/\P p.1 p.2=false:=by
       rcases lo with h|h|h
       . exact yj ⟨h.1,h.2.1⟩ h6
       . exact yj ⟨h.1,h.2.1⟩ hh
       . exact h
      have lr:p.2∉q:=zp.mp V ls.2.1;rw[if_pos ls.1,if_neg lr,qv];intro a ha1 ha2;have ht:=ly.1.2 p.1 a p.2 (J ha1).2 (J ha2).2;rw[ls.2.2] at ht;exact y5 ht
 ·
  rw[wv];intro⟨u,N⟩;dsimp only[φ];by_cases hx:u∈k
  . rw[if_pos hx];exact q9 (h91 u hx).2
  . rw[if_neg hx];have lt:u∈d:=(qc N).elim (λh=>yj h hx) id;have h1:=(h35 u lt).1.2;have hg:=yk Fin.val (h35 u lt).2;by_cases l0:u∈o
    . rw[if_pos l0];have h03:=(J l0).2;rw[if_pos (by omega)] at h1;exact q9 h1
    . rw[if_neg l0];have hn03:¬((τ u).val=0\/(τ u).val=3):=λh=>l0 (Q ⟨lt,h⟩);rw[if_neg (by omega)] at h1;exact q9 h1
 ·
  rw[wv];intro⟨u,N⟩;dsimp only[φ];by_cases hx:u∈m
  . rw[if_pos hx];exact q9 (h90 u hx)
  . rw[if_neg hx];have lt:u∈g:=(qc N).elim (λh=>yj h hx) id;have h2:=(h34 u lt).1;have hg:=yk Fin.val (h34 u lt).2;dsimp only[bm] at h2;by_cases l0:u∈q
    . rw[if_pos l0];have h0:=(J l0).2;rw[if_pos (by omega)] at h2;exact q9 h2
    . rw[if_neg l0];have hn0:(τ u).val≠0:=λh=>l0 (Q ⟨lt,h⟩);rw[if_neg (by omega)] at h2;exact q9 h2
 ·
  rw[wv];intro⟨c,T⟩;dsimp only[φ];refine Q ⟨Q ⟨q7
   ⟨q9 (y9),q9 (y9)⟩,
   λa ha y hy hab=>?_⟩,h92 c T⟩
  rw[←h89] at hab;have hac:=ly.1.2 a y c (J hab).2 (J hy).2;rw[(J ha).2] at hac;exact y5 hac
 ·
  rw[wv];intro⟨z,H⟩;dsimp only[φ];have am:=h93 z H;exact Q ⟨q7 ⟨ya,q7 ⟨q9 am.1.1,q7 ⟨q9 am.1.2.1,q9 am.1.2.2.1⟩⟩⟩,am⟩
have h81:Set.InjOn φ ↑Fib:=by
 intro I h97 K h98 heq;obtain⟨_,hq,R,h58,⟨_,_,_,l5,l6,_⟩,_,h17,_,h18⟩:=J h97;obtain⟨_,hr,W,h59,⟨_,_,_,l7,l8,_⟩,_,h19,_,h20⟩:=J h98;have la:=bt hq R L M h9 hb
  (λz H=>(l6 z H).2) (λz H=>(l5 z H).2)
  (λz H=>(l6 z H).1.1) (λz H=>(l5 z H).1)
 have lb:=bt hr W L M h9 hb
  (λz H=>(l8 z H).2) (λz H=>(l7 z H).2)
  (λz H=>(l8 z H).1.1) (λz H=>(l7 z H).1)
 simp only[φ,yx] at heq;obtain⟨⟨heB,heA⟩,⟨⟨h40,h41⟩,⟨⟨h42,h99⟩,⟨⟨⟨h60,h61⟩,⟨h62,h63⟩⟩,⟨⟨h64,h65⟩,⟨⟨h43,h44⟩,⟨as,⟨h14,h66⟩⟩⟩⟩⟩⟩⟩⟩:=heq;have hn:∀u∈b,∀v∈b,u≠v->I u v=K u v:=bv h23
  (λu N v hv h=>R.1.2.2.2.2.2.1 u (L N) v (L hv) h)
  (λu N v hv h=>W.1.2.2.2.2.2.1 u (L N) v (L hv) h)
  (λz H c T=>la.1 z (yb H) c (L T))
  (λz H c T=>lb.1 z (yb H) c (L T))
  (λv hv u N=>by obtain⟨lz,hg⟩:=J hv;exact la.2.1 v lz hg u N)
  (λv hv u N=>by obtain⟨lz,hg⟩:=J hv;exact lb.2.1 v lz hg u N)
  h17 h19 h60 h61 h62
 have ho:∀u∈D,∀v∈D,u≠v->I u v=K u v:=bv h24
  (λu N v hv h=>R.1.2.2.2.2.2.1 u (M N) v (M hv) h)
  (λu N v hv h=>W.1.2.2.2.2.2.1 u (M N) v (M hv) h)
  (λz H c T=>la.1 z (yc H) c (M T))
  (λz H c T=>lb.1 z (yc H) c (M T))
  (λv hv u N=>by obtain⟨lz,hg⟩:=J hv;exact la.2.2.1 v lz hg u N)
  (λv hv u N=>by obtain⟨lz,hg⟩:=J hv;exact lb.2.2.1 v lz hg u N)
  h18 h20 h63 h64 h65
 have l1:∀z∈d∪g,∀c∈C,I z c=K z c/\I c z=K c z:=by
  intro z H c T;have hne:z≠c:=λh=>qv.mp hCZ T (h ▸ (qc H).elim (λh=>h9 h) (λh=>hb h));rcases qc T with hc12|hc0
  . rcases qc hc12 with hc1|hc2
    . rcases qc H with Y|h3
      . exact⟨hn z (yc Y) c (yb hc1) hne,
         hn c (yb hc1) z (yc Y) hne.symm⟩
      . have hf1':=la.1 z H c T;have hf2':=lb.1 z H c T;have S:=yl h44 ⟨(z,c),q7 ⟨h3,hc1⟩⟩;by_cases h1:(τ z).val=1
        . simp only[h1,↓reduceIte] at hf1' hf2' S;exact⟨by rw[hf1',hf2'],S⟩
        . simp only[h1,↓reduceIte] at hf1' hf2' S;exact⟨S,by rw[hf1',hf2']⟩
    . rcases qc H with Y|h3
      . have hf1':=la.1 z H c T;have hf2':=lb.1 z H c T;have S:=yl h43 ⟨(z,c),q7 ⟨Y,hc2⟩⟩;by_cases h1:(τ z).val=1
        . simp only[h1,↓reduceIte] at hf1' hf2' S;exact⟨by rw[hf1',hf2'],S⟩
        . simp only[h1,↓reduceIte] at hf1' hf2' S;exact⟨S,by rw[hf1',hf2']⟩
      . exact⟨ho z (yc h3) c (yb hc2) hne,
         ho c (yb hc2) z (yc h3) hne.symm⟩
  . have hzZ:z∈Z:=(qc H).elim (λh=>h9 h) (λh=>hb h);exact⟨yl h14 ⟨(z,c),yc (q7 ⟨hzZ,hc0⟩)⟩,yl h14 ⟨(c,z),yb (q7 ⟨hc0,hzZ⟩)⟩⟩
 have h16:∀z∈Z,gv I A B C z=gv K A B C z:=by
  intro z H;have hv1:=gw hq R H;have hv2:=gw hr W H;rcases qc H with hz01|h3
  . rcases qc hz01 with hz0|Y
    . exact yl h99 ⟨z,hz0⟩
    . have an:(gv I A B C z).1=(gv K A B C z).1:=by rw[(l6 z Y).2,(l8 z Y).2]
      have lu:(gv I A B C z).2.1=(gv K A B C z).2.1:=by
       have hR:=yl h40 ⟨z,yc Y⟩;have hnC:z∉k:=zp.mp a8 Y;simp only[hnC,↓reduceIte] at hR;by_cases N:z∈o
       . simp only[N,↓reduceIte] at hR;exact hR
       . simp only[N,↓reduceIte] at hR;have h1':(gv I A B C z).2.1⊆A:=hv1.1;have h2':(gv K A B C z).2.1⊆A:=hv2.1;rw[←Finset.sdiff_sdiff_eq_self h1',←Finset.sdiff_sdiff_eq_self h2',hR]
      have lv:(gv I A B C z).2.2.1=(gv K A B C z).2.2.1:=by
       have hB:=yl heB ⟨z,yc Y⟩;have hif:(z∈o<->((τ z).val=0\/(τ z).val=3)):=by simp only[o,wa,Y,z5]
       rw[(bu (l6 z Y).2).2.1,(bu (l8 z Y).2).2.1];simpa only[hif] using hB
      have lw:(gv I A B C z).2.2.2=(gv K A B C z).2.2.2:=by
       rw[(bu (l6 z Y).2).2.2,(bu (l8 z Y).2).2.2];split_ifs
       . ext c;simp only[wa];exact ko λT=>by rw[(l1 z (yb Y) c T).2]
       . ext c;simp only[wa];exact ko λT=>by rw[(l1 z (yb Y) c T).1]
      ext1;· exact an
      . ext1;· exact lu
        . ext1;· exact lv
          . exact lw
  . have an:(gv I A B C z).1=(gv K A B C z).1:=by rw[(l5 z h3).2,(l7 z h3).2]
    have lu:(gv I A B C z).2.1=(gv K A B C z).2.1:=by
     have hA:=yl heA ⟨z,yc h3⟩;have hif:(z∈q<->(τ z).val=0):=by simp only[q,wa,h3,z5]
     rw[(bu (l5 z h3).2).1,(bu (l7 z h3).2).1];simpa only[hif] using hA
    have lv:(gv I A B C z).2.2.1=(gv K A B C z).2.2.1:=by
     have hR:=yl h41 ⟨z,yc h3⟩;have hnC:z∉m:=zp.mp a9 h3;simp only[hnC,↓reduceIte] at hR;by_cases N:z∈q
     . simp only[N,↓reduceIte] at hR;have hs1:(gv I A B C z).2.2.1⊆B:=hv1.2.1;have hs2:(gv K A B C z).2.2.1⊆B:=hv2.2.1;rw[←Finset.sdiff_sdiff_eq_self hs1,←Finset.sdiff_sdiff_eq_self hs2,hR]
     . simp only[N,↓reduceIte] at hR;exact hR
    have lw:(gv I A B C z).2.2.2=(gv K A B C z).2.2.2:=by
     rw[(bu (l5 z h3).2).2.2,(bu (l7 z h3).2).2.2];split_ifs
     . ext c;simp only[wa];exact ko λT=>by rw[(l1 z (yc h3) c T).2]
     . ext c;simp only[wa];exact ko λT=>by rw[(l1 z (yc h3) c T).1]
    ext1;· exact an
    . ext1;· exact lu
      . ext1;· exact lv
        . exact lw
 have b4:Z=(A∪B∪C)ᶜ:=R.2.1;have ar:∀z∈Z,∀w∈A∪B∪C,I z w=K z w/\I w z=K w z:=λz H=>b9 hq hr R W H (h16 z H)
 funext x y
 by_cases a4:x∈Z
 . by_cases hl:y∈Z
   . by_cases h7:x=y
     . subst h7;rw[hq.1.1 x,hr.1.1 x]
     . by_cases h0:x∈r\/y∈r
       . exact yl h66 ⟨(x,y),h0.elim
          (λh=>yb (q7 ⟨h,hl⟩))
          (λh=>yc (q7 ⟨a4,h⟩))⟩
       . have h82:x∈d\/x∈g:=by
          rcases qc a4 with h01|h2
          . exact yh ((qc h01).elim (λh=>yj (yh h) h0) id)
          . exact yi h2
         have lx:y∈d\/y∈g:=by
          rcases qc hl with h01|h2
          . exact yh ((qc h01).elim (λh=>yj (yi h) h0) id)
          . exact yi h2
         rcases h82 with lc|ld<;>rcases lx with h8|hf
         . exact hn x (yc lc) y (yc h8) h7
         . have hf1':=la.2.2.2 x lc y hf;have hf2':=lb.2.2.2 x lc y hf;have S:=yl as ⟨(x,y),q7 ⟨lc,hf⟩⟩;by_cases T:(τ y).val=0\/(τ x).val=1\/(τ x).val=2
           . simp only[T,↓reduceIte] at hf1' hf2';rw[hf1',hf2']
           . simp only[T,↓reduceIte] at S;exact S
         . have hf1':=la.2.2.2 y h8 x ld;have hf2':=lb.2.2.2 y h8 x ld;have S:=yl as ⟨(y,x),q7 ⟨h8,ld⟩⟩;by_cases T:(τ x).val=0\/(τ y).val=1\/(τ y).val=2
           . simp only[T,↓reduceIte] at S;exact S
           . simp only[T,↓reduceIte] at hf1' hf2';rw[hf1',hf2']
         . exact ho x (yc ld) y (yc hf) h7
   . have l2:y∈A∪B∪C:=by rw[b4,qx] at hl;push Not at hl;exact hl
     exact (ar x a4 y l2).1
 . have h13:x∈A∪B∪C:=by rw[b4,qx] at a4;push Not at a4;exact a4
   by_cases hl:y∈Z
   . exact (ar y hl x h13).2
   . have l2:y∈A∪B∪C:=by rw[b4,qx] at hl;push Not at hl;exact hl
     rcases qc h13 with hxAB|a5
     . rcases qc hxAB with a6|a0
       . rcases qc l2 with a1|a7
         . rcases qc a1 with lf|hk
           . by_cases h7:x=y
             . subst h7;rw[hq.1.1 x,hr.1.1 x]
             . rw[y6.mpr λh=>h7 (R.1.2.2.2.1 x a6 y lf h),
                y6.mpr λh=>h7 (W.1.2.2.2.1 x a6 y lf h)]
           . have X:(x,y)∈g1 I A B<->(x,y)∈g1 K A B:=by rw[h58,h59]
             simp only[g1,wa,wb,a6,hk,z5] at X;exact z6.mpr X
         ·
           rcases qc a7 with lx|hy0
           . rcases qc lx with h8|hf
             . have hR:=yl h40 ⟨y,yb h8⟩;simp only[h8,↓reduceIte] at hR;have X:=yw.mp hR x;simp only[wa,a6,z5] at X;cases h1':I x y<;>cases h2':K x y
               . rfl
               . exfalso;rw[h1',h2'] at X;exact y5 (X.mp rfl).symm
               . exfalso;rw[h1',h2'] at X;exact y5 (X.mpr rfl).symm
               . rfl
             . have hA:=yl heA ⟨y,yb hf⟩;have hnU:y∉q:=λh=>qv.mp a9 hf (J h).1;simp only[hnU,↓reduceIte] at hA;have X:=yw.mp hA x;simp only[wa,a6,z5] at X;exact z6.mpr X
           . have h0:=yk Prod.fst (yl h42 ⟨y,hy0⟩);have X:=yw.mp h0 x;simp only[wa,a6,z5] at X;cases h1':I x y<;>cases h2':K x y
             . rfl
             . exfalso;rw[h1',h2'] at X;exact y5 (X.mp rfl).symm
             . exfalso;rw[h1',h2'] at X;exact y5 (X.mpr rfl).symm
             . rfl
       . rcases qc l2 with a1|a7
         . rcases qc a1 with lf|hk
           . rw[R.1.2.2.2.2.2.2.1 x a0 y lf,W.1.2.2.2.2.2.2.1 x a0 y lf]
           . by_cases h7:x=y
             . subst h7;rw[hq.1.1 x,hr.1.1 x]
             . rw[y6.mpr λh=>h7 (R.1.2.2.2.2.1 x a0 y hk h),
                y6.mpr λh=>h7 (W.1.2.2.2.2.1 x a0 y hk h)]
         ·
           rcases qc a7 with lx|hy0
           . rcases qc lx with h8|hf
             . have hB:=yl heB ⟨y,yb h8⟩;have hnU:y∉o:=λh=>qv.mp a8 h8 (J h).1;simp only[hnU,↓reduceIte] at hB;have X:=yw.mp hB x;simp only[wa,a0,z5] at X;exact z6.mpr X
             . have hR:=yl h41 ⟨y,yb hf⟩;simp only[hf,↓reduceIte] at hR;have X:=yw.mp hR x;simp only[wa,a0,z5] at X;exact z6.mpr X
           . have h0:=yk Prod.snd (yl h42 ⟨y,hy0⟩);have X:=yw.mp h0 x;simp only[wa,a0,z5] at X;exact z6.mpr X
     . rcases qc l2 with a1|a7
       . rcases qc a1 with lf|hk
         . rw[R.1.2.2.2.2.2.2.2.2 x a5 y lf,W.1.2.2.2.2.2.2.2.2 x a5 y lf]
         . rw[R.1.2.2.2.2.2.2.2.1 x a5 y hk,W.1.2.2.2.2.2.2.2.1 x a5 y hk]
       . by_cases h7:x=y
         . subst h7;rw[hq.1.1 x,hr.1.1 x]
         . rw[y6.mpr λh=>h7 (R.1.2.2.2.2.2.1 x a5 y a7 h),
            y6.mpr λh=>h7 (W.1.2.2.2.2.2.1 x a5 y a7 h)]
have hGB:#aa<=3^(#i*#B)*2^((#b-2*#i)*#B):=os b B i hM1 ll;have hGA:#ab<=3^(#j*#A)*2^((#D-2*#j)*#A):=os D A j hM2 lm;have hR1:#lh=2^(#b*#h4):=by dsimp only[lh];rw[ww,prod_const,wq,zl,qo,←yg,z3 #h4]
have hR2:#li=2^(#D*#h5):=by dsimp only[li];rw[ww,prod_const,wq,zl,qo,←yg,z3 #h5]
have hMC0:#lj<=2^(#t*(431*n/1000)):=by
 dsimp only[lj];rw[ww,prod_const,wq,zl];have hAu:#A<=51*n/100+1:=by omega
 calc #ap^#t<=(2^(431*n/1000))^#t:=y1 (bl hn7 hAu hBu ao) _
  _=2^(#t*(431*n/1000)):=by rw[←yg,z3]
have hMZ0:#lk<=2^(#r*(488*n/1000)):=by
 dsimp only[lk];rw[ww,prod_const,wq,zl]
 calc #aq^#r<=(2^(488*n/1000))^#r:=y1 (br hn7 h80 hBl hBu h15 ao) _
  _=2^(#r*(488*n/1000)):=by rw[←yg,z3]
have hV1:#au<=2*#i:=(qr _ _).trans (by
 have:=j7 (f:=Prod.fst) (s:=i)
 have:=j7 (f:=Prod.snd) (s:=i);omega)
have hV2:#av<=2*#j:=(qr _ _).trans (by
 have:=j7 (f:=Prod.fst) (s:=j)
 have:=j7 (f:=Prod.snd) (s:=j);omega)
have h29:#hs<=2*#i:=(qk z8).trans hV1;have h83:#ac<=2*#i:=(qk z8).trans hV1;have h30:#hw<=2*#j:=(qk z8).trans hV2;have h84:#ae<=2*#j:=(qk z8).trans hV2;have h52:#ad<=4*#i*#d:=(qr _ _).trans (by rw[qn,qn];nlinarith only[h29]);have h53:#af<=4*#j*#g:=(qr _ _).trans (by rw[qn,qn];nlinarith only[h30]);have h54:#ag<=2*#t*#Z:=(qr _ _).trans (by rw[qn,qn];ring_nf;exact le_rfl);have h55:#ah<=2*#r*#Z:=(qr _ _).trans (by rw[qn,qn];ring_nf;exact le_rfl);have hj:∀(E:q0 n),#(yo:Finset ({e:Fin n × Fin n // e∈E}->Bool))=2^#E:=λE=>by
 simp only[wq,jn,jo,zl]
have h119:#aw<=2^(2*#i*#k):=(hj _).le.trans (y8 (by rw[qn];exact yd h29));have h120:#ax<=2^(2*#i*#d):=(hj _).le.trans (y8 (by rw[qn];exact yd h83));have h121:#ay<=2^(4*#i*#d):=(hj _).le.trans (y8 h52);have h122:#az<=2^(2*#j*#m):=(hj _).le.trans (y8 (by rw[qn];exact yd h30));have h123:#b0<=2^(2*#j*#g):=(hj _).le.trans (y8 (by rw[qn];exact yd h84));have h124:#b1<=2^(4*#j*#g):=(hj _).le.trans (y8 h53);have h31:#ai=2^(#d*#m):=(hj _).trans (by rw[qn]);have h32:#aj=2^(#g*#k):=(hj _).trans (by rw[qn]);have h33:#ak=2^(#d*#g):=(hj _).trans (by rw[qn]);have h125:#b2<=2^(2*#t*#Z):=(hj _).le.trans (y8 h54);have h126:#b3<=2^(2*#r*#Z):=(hj _).le.trans (y8 h55)
calc #Fib<=#ln:=qy φ h49 h81
 _=(#aa*#ab)*((#lh*#li)*((#lj*#lk)*(((#aw*#ax)*(#ay*#az))*((#b0*#b1)*((#ai*#aj)*(#ak*(#b2*#b3))))))):=by simp only[ln,qn]
 _<=(3^(#i*#B)*2^((#b-2*#i)*#B)*(3^(#j*#A)*2^((#D-2*#j)*#A)))*((2^(#b*#h4)*2^(#D*#h5))*((2^(#t*(431*n/1000))*2^(#r*(488*n/1000)))*(((2^(2*#i*#k)*2^(2*#i*#d))*(2^(4*#i*#d)*2^(2*#j*#m)))*((2^(2*#j*#g)*2^(4*#j*#g))*((2^(#d*#m)*2^(#g*#k))*(2^(#d*#g)*(2^(2*#t*#Z)*2^(2*#r*#Z)))))))):=by rw[hR1,hR2,h31,h32,h33];gcongr
 _=(3^(#i*#B)*2^((#b-2*#i)*#B)*2^(2*#i*#k+6*#i*#d))*(3^(#j*#A)*2^((#D-2*#j)*#A)*2^(2*#j*#m+6*#j*#g))*2^(#d*#m+#g*#k+#d*#g +#t*(431*n/1000)+2*#t*#Z +#r*(488*n/1000)+2*#r*#Z +#b*#h4+#D*#h5):=by
  rw[show 6*#i*#d=2*#i*#d+4*#i*#d by ring,show 6*#j*#g=2*#j*#g+4*#j*#g by ring]
  simp only[yf];ring}
open Classical in
lemma bz {n:ℕ} (l0:10^7<=n) {A B o q k j f i:l n} {D:q0 n} {τ : Fin n->Fin 4} (hi:Disjoint o q) (hj:Disjoint o k) (hk:Disjoint q k) (hl:Disjoint f i) (hm:Disjoint f j) (hn:Disjoint i j) (ho:Disjoint (o∪q∪k) (j∪f∪i)) (l2:435*n/1000 < #A) (la:49*n/100<=#B) (lb:#B<=51*n/100) (h7:#A+#B+#(o∪q∪k)+#(j∪f∪i)=n) (h8:#(j∪f∪i)<=n/100000) (hq:¬g8 A B D (55*n/10000)):
 let C:=o∪q∪k;let Z:=j∪f∪i
 let d:=o∪f;let e:=q∪i
 let N:=gj A B D;let R:=bj A B D;
 #((q1 n).filter λP =>
  q4 P/\vf P A B C Z/\g1 P A B=D/\
  bw P A B o q k j f i D τ)*
  2^(#A*#B)<=
  (n+1)^2*2^(n^2/4+#d*#N+#e*#R):=by{
classical
intro C Z d e N R;have hTot':#A+#B+#C+#Z=n:=h7;have hZle':#Z<=n/100000:=h8;have hf:#A+#B+#C<=n:=by omega
let h0:=f.filter λz=>(τ z).val=0\/(τ z).val=3;let S:=o∪f.filter (λz=>(τ z).val=1\/(τ z).val=2);let h4:=i.filter λz=>(τ z).val=0;let T:=q∪i.filter (λz=>(τ z).val=1\/(τ z).val=2\/(τ z).val=3);let I (P:Rel n) (u v:Fin n):Prop:=
 (u∈h0/\v∈h0/\P u v=true)\/(u∈S/\v∈S/\P u v=true)\/(u∈h0/\v∈S/\P u v=false)
let K (P:Rel n) (u v:Fin n):Prop:=
 (u∈h4/\v∈h4/\P u v=true)\/(u∈T/\v∈T/\P u v=true)\/(u∈h4/\v∈T/\P u v=false)
let hd:=(q1 n).filter λP =>
 q4 P/\vf P A B C Z/\g1 P A B=D/\
 bw P A B o q k j f i D τ
let a:=(O (d×ˢd)).filter λM=>ry (λ_ _=>True) d M;let b:=(O (e×ˢe)).filter λM=>ry (λ_ _=>True) e M;let h5 (x y:q0 n):=hd.filter λP =>
 (∀p∈x,I P p.1 p.2)/\
 (∀u∈d,∀v∈d,u≠v->I P u v->(∃p∈x,u=p.1\/u=p.2)\/(∃p∈x,v=p.1\/v=p.2))/\
 (∀p∈y,K P p.1 p.2)/\
 (∀u∈e,∀v∈e,u≠v->K P u v->(∃p∈y,u=p.1\/u=p.2)\/(∃p∈y,v=p.1\/v=p.2))
have hz:hd⊆(a×ˢb).biUnion λp=>h5 p.1 p.2:=by
 intro P Y;obtain⟨x,G,hx⟩:=rz (I P) d;obtain⟨y,H,hy⟩:=rz (K P) e;exact qh ⟨(x,y),q7
  ⟨Q ⟨q9 λp c=>q7 ⟨(G.1 p c).1,(G.1 p c).2.1⟩,⟨λp c=>⟨(G.1 p c).1,(G.1 p c).2.1,(G.1 p c).2.2.1,trivial⟩,G.2⟩⟩,Q ⟨q9 λp c=>q7 ⟨(H.1 p c).1,(H.1 p c).2.1⟩,⟨λp c=>⟨(H.1 p c).1,(H.1 p c).2.1,(H.1 p c).2.2.1,trivial⟩,H.2⟩⟩⟩,
  Q ⟨Y,λp c=>(G.1 p c).2.2.2,gs hx,λp c=>(H.1 p c).2.2.2,gs hy⟩⟩
have L:=@gg n;have F:=@gh n;have W:∀(w m V ci zi:ℕ),2*m<=w->435*n/1000<=V->ci<=75*n/1000+2->zi<=n/100000->(n^2)^m*(3^(m*V)*2^((w-2*m)*V)*2^(2*m*ci+6*m*zi))<=2^(w*V):=by
 intro w m V ci zi lh hV lr ls;have hr:n+1<=2^(n/100000):=bc (ym (by norm_num) l0);have l9:n^2<=2^(2*(n/100000)):=by
  calc n^2<=(n+1)^2:=y1 (y4 n) 2
   _<=(2^(n/100000))^2:=y1 hr 2
   _=2^(2*(n/100000)):=by rw[←yg,z3]
 have l3:m*(2*(n/100000))+(2*m*ci+6*m*zi)<=2*(m*V/5):=by
  have h1:2*(n/100000)+2*ci+6*zi<=2*(V/5):=by omega
  have h2:m*(2*(n/100000)+2*ci+6*zi)<=m*(2*(V/5)):=wy m h1;have h3:m*(V/5)<=m*V/5:=by
   have ha:(V/5)*5<=V:=y2 V 5;have hb:m*(V/5)*5<=m*V:=by
    calc m*(V/5)*5=m*((V/5)*5):=by ring
     _<=m*V:=wy m ha
   omega
  linarith only[h2,h3]
 have l4:4^(m*V)=2^(2*m*V):=by rw[show 4=2^2 by norm_num,←yg];congr 1;ring
 have h9:2*m*V+(w-2*m)*V=w*V:=by rw[←add_mul,Nat.add_sub_of_le lh]
 calc (n^2)^m*(3^(m*V)*2^((w-2*m)*V)*2^(2*m*ci+6*m*zi))<=(2^(2*(n/100000)))^m*(3^(m*V)*2^((w-2*m)*V)*2^(2*m*ci+6*m*zi)):=by gcongr
  _=(3^(m*V)*2^(m*(2*(n/100000))+(2*m*ci+6*m*zi)))*2^((w-2*m)*V):=by rw[←yg,z3 (2*(n/100000)) m,yf];ring
  _<=(3^(m*V)*2^(2*(m*V/5)))*2^((w-2*m)*V):=yd (ye (y8 l3))
  _<=4^(m*V)*2^((w-2*m)*V):=yd (oc (m*V))
  _=2^(2*m*V+(w-2*m)*V):=by rw[l4,←yf]
  _=2^(w*V):=by rw[h9]
have he:#C<=75*n/1000+2:=by omega
have ht:#o<=75*n/1000+2:=(qk (wm.trans wm)).trans he;have hu:#q<=75*n/1000+2:=(qk (wn.trans wm)).trans he;have hv:#f<=n/100000:=(qk (wn.trans wm)).trans h8;have hw:#i<=n/100000:=(qk wn).trans h8;let r:=2^(#f*#q+#i*#o+#f*#i +
 #k*(431*n/1000)+2*#k*#Z +
 #j*(488*n/1000)+2*#j*#Z +
 #d*#N+#e*#R)
have hc:∑p∈a×ˢb,#(h5 p.1 p.2)<=(n+1)^2*2^(#d*#B+#e*#A)*r:=by
 rw[←qz (g:=λp=>(#(p.1),#(p.2)))
  (t:=yp (n+1)×ˢyp (n+1))]
 . calc _<=∑_mm∈yp (n+1)×ˢyp (n+1),2^(#d*#B+#e*#A)*r:=by
         apply qm;intro⟨m1,m2⟩ _;by_cases X:2*m1<=#d/\2*m2<=#e
         . have h6:#((a×ˢb).filter λp=>(#(p.1),#(p.2))=(m1,m2))<=
            (n^2)^m1*(n^2)^m2:=by
            have l5:((a×ˢb).filter λp=>(#(p.1),#(p.2))=(m1,m2))⊆(a.filter λM=>#M=m1)×ˢ(b.filter λM=>#M=m2):=by intro⟨x,y⟩ c;obtain⟨Y,E⟩:=J c;simp only[yx] at E;exact q7 ⟨Q ⟨(q6 Y).1,E.1⟩,Q ⟨(q6 Y).2,E.2⟩⟩
            exact (qk l5).trans (by
             rw[qn];exact wz (F d m1) (F e m2))
           calc _<=∑_p∈(a×ˢb).filter (λp=>(#(p.1),#(p.2))=(m1,m2)),((3^(m1*#B)*2^((#d-2*m1)*#B)*2^(2*m1*#o+6*m1*#f))*(3^(m2*#A)*2^((#e-2*m2)*#A)*2^(2*m2*#q+6*m2*#i))*r):=by
                 apply qm;intro⟨x,y⟩ c;obtain⟨Y,E⟩:=J c;simp only[yx] at E;have lc:=(J (q6 Y).1).2;have ld:=(J (q6 Y).2).2;have le:=bx l0 hi hj hk hl hm hn ho
                  l2 la lb hf hq lc ld (τ:=τ)
                 rw[←E.1,←E.2];have hh:h5 x y=(q1 n).filter (λP =>
                  q4 P/\vf P A B C Z/\g1 P A B=D/\
                  bw P A B o q k j f i D τ/\
                  (∀p∈x,I P p.1 p.2)/\
                  (∀u∈d,∀v∈d,u≠v->I P u v->(∃p∈x,u=p.1\/u=p.2)\/(∃p∈x,v=p.1\/v=p.2))/\
                  (∀p∈y,K P p.1 p.2)/\
                  (∀u∈e,∀v∈e,u≠v->K P u v->(∃p∈y,u=p.1\/u=p.2)\/(∃p∈y,v=p.1\/v=p.2))):=by
                  ext P;simp only[h5,hd,wa,kt]
                 rw[hh];exact le
            _=#((a×ˢb).filter λp=>(#(p.1),#(p.2))=(m1,m2))*((3^(m1*#B)*2^((#d-2*m1)*#B)*2^(2*m1*#o+6*m1*#f))*(3^(m2*#A)*2^((#e-2*m2)*#A)*2^(2*m2*#q+6*m2*#i))*r):=by rw[qp,y7]
            _<=((n^2)^m1*(n^2)^m2)*((3^(m1*#B)*2^((#d-2*m1)*#B)*2^(2*m1*#o+6*m1*#f))*(3^(m2*#A)*2^((#e-2*m2)*#A)*2^(2*m2*#q+6*m2*#i))*r):=yd h6
            _=((n^2)^m1*(3^(m1*#B)*2^((#d-2*m1)*#B)*2^(2*m1*#o+6*m1*#f)))*((n^2)^m2*(3^(m2*#A)*2^((#e-2*m2)*#A)*2^(2*m2*#q+6*m2*#i)))*r:=by ring
            _<=2^(#d*#B)*2^(#e*#A)*r:=yd (wz
             (W #d m1 #B #o #f X.1 (by omega) ht hv)
             (W #e m2 #A #q #i X.2 (by omega) hu hw))
            _=2^(#d*#B+#e*#A)*r:=by rw[←yf]
         . have lf:(a×ˢb).filter (λp=>(#(p.1),#(p.2))=(m1,m2))=∅:=by
            rw[zf];intro⟨x,y⟩ c;obtain⟨Y,E⟩:=J c;simp only[yx] at E;exact X ⟨E.1 ▸ L d x (J (q6 Y).1).2,E.2 ▸ L e y (J (q6 Y).2).2⟩
           rw[lf,jx];exact zo _
    _=(n+1)^2*2^(#d*#B+#e*#A)*r:=by rw[qp,qn,wr,y7,←sq];ring
 . intro⟨x,y⟩ c;have h1:=L d x (J (q6 c).1).2;have h2:=L e y (J (q6 c).2).2;have lm:#d<=n:=(zt d);have ln:#e<=n:=(zt e);dsimp only;exact q7 ⟨w7.mpr (by omega),w7.mpr (by omega)⟩
have l1:#A*#B+(#d*#B+#e*#A)+(#f*#q+#i*#o+#f*#i +#k*(431*n/1000)+2*#k*#Z +#j*(488*n/1000)+2*#j*#Z)<=n^2/4:=by
 have l6:#d=#o+#f:=qs
  (Disjoint.mono (wm.trans wm) (wn.trans wm) ho)
 have l7:#e=#q+#i:=qs
  (Disjoint.mono (wn.trans wm) wn ho)
 have lp:#C=#o+#q+#k:=by dsimp only[C];rw[qs (jg.mpr ⟨hj,hk⟩),qs hi]
 have lq:#Z=#j+#f+#i:=by dsimp only[Z];rw[qs (jg.mpr ⟨hn.symm,hl⟩),qs hm.symm]
 have li:#k*(431*n/1000)+2*#k*#Z<=#k*#B:=by
  have h1:431*n/1000+2*#Z<=#B:=by omega
  calc #k*(431*n/1000)+2*#k*#Z=#k*(431*n/1000+2*#Z):=by ring
   _<=#k*#B:=ye h1
 have lj:#j*(488*n/1000)+2*#j*#Z<=#j*#B:=by
  have h1:488*n/1000+2*#Z<=#B:=by omega
  calc #j*(488*n/1000)+2*#j*#Z=#j*(488*n/1000+2*#Z):=by ring
   _<=#j*#B:=ye h1
 let U:=#A+#o+#f+#k+#j;let V:=#B+#q+#i;have lg:U+V=n:=by dsimp only[U,V];omega
 have l8:#A*#B+(#d*#B+#e*#A)+(#f*#q+#i*#o+#f*#i+#k*#B+#j*#B)<=U*V:=by rw[l6,l7];dsimp only[U,V];nlinarith only
 have lo:4*(U*V)<=n^2:=by
  have h2:(U+V)^2=n^2:=by rw[lg]
  zify at h2 ⊢;nlinarith only[h2,kn ((U : ℤ)- V)]
 omega
calc #hd*2^(#A*#B)<=((n+1)^2*2^(#d*#B+#e*#A)*r)*2^(#A*#B):=yd (((qk hz).trans qq).trans hc)
 _=(n+1)^2*2^((#A*#B+(#d*#B+#e*#A)+(#f*#q+#i*#o+#f*#i +#k*(431*n/1000)+2*#k*#Z +#j*(488*n/1000)+2*#j*#Z))+#d*#N+#e*#R):=by dsimp only[r];simp only[yf];ring
 _<=(n+1)^2*2^(n^2/4+#d*#N+#e*#R):=ye (y8 (by omega))}
open Classical in
lemma f0 : ∀ᶠ n:ℕ in Filter.atTop,#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\¬g8 A B (g1 P A B) (55*n/10000))*2^(n/1000)<=
 q5 n:=by{
filter_upwards [Filter.eventually_ge_atTop (10^10)] with n hn10
classical
have ai:10^7<=n:=ym (by norm_num) hn10;have aj:10^6<=n:=ym (by norm_num) hn10;have lg:n+1<=2^(n/100000):=bc (ym (by norm_num) hn10);let U:=55*n/10000;let v (X:l n):=(O X).filter λT=>#T<=n/100000;have K:∀X:l n,#(v X)<=2^(19*n/100000+19):=λX =>
 (oo X ((zt X))).trans (ol n)
let F:=(O (q2 n)).filter λB =>
 49*n/100<=#B/\#B<=51*n/100
have hj:∀(A B f g j i d e:l n) (τ : Fin n->Fin 4),Disjoint f g->Disjoint f j->Disjoint g j->Disjoint d e->Disjoint d i->Disjoint e i->Disjoint (f∪g∪j) (i∪d∪e)->435*n/1000 < #A->49*n/100<=#B->#B<=51*n/100->#A+#B+#(f∪g∪j)+#(i∪d∪e)=n->#(i∪d∪e)<=n/100000->
 let C:=f∪g∪j;let Z:=i∪d∪e;
 #((q1 n).filter λP =>
  let I:=g1 P A B
  q4 P/\vf P A B C Z/\¬g8 A B I U/\
  bw P A B f g j i d e I τ)<=
  2*(n+1)^2*2^(38*n/100000+38)*2^(n^2/4):=by
 intro A B f g j i d e τ ho hp hr hs ht hu l1 hv a3 aq hm l4 C Z;have hTot':#A+#B+#C+#Z=n:=hm;have hZle':#Z<=n/100000:=l4;let w:=f∪d;let b:=g∪e;have ah:#w+#b<=7502*n/100000:=by
  have k:#w<=#f+#d:=qr _ _;have t:#b<=#g+#e:=qr _ _;have hCc:#C=#f+#g+#j:=by dsimp only[C];rw[qs (jg.mpr ⟨hp,hr⟩),qs ho]
  have hZc:#Z=#i+#d+#e:=by dsimp only[Z];rw[qs (jg.mpr ⟨hu.symm,hs⟩),qs ht.symm]
  omega
 let lh:=(q1 n).filter λP =>
  let I:=g1 P A B
  q4 P/\vf P A B C Z/\¬g8 A B I U/\
  bw P A B f g j i d e I τ
 let o (ab:l n × l n):=lh.filter λP =>
  gj A B (g1 P A B)=ab.1/\bj A B (g1 P A B)=ab.2
 have Y:∀ab∈O A×ˢO B,#(o ab)*2^(max #(ab.1) #(ab.2)*(49*n/10000))<=(n+1)^2*2^(n^2/4):=by
  intro⟨Ab,Bb⟩ L;have ak:Ab⊆A:=q8 (q6 L).1;have l9:Bb⊆B:=q8 (q6 L).2;let H:=(O (A×ˢB)).filter λG =>
   ¬g8 A B G U/\gj A B G=Ab/\bj A B G=Bb
  have le:#H*2^(max #Ab #Bb*(80*n/1000))<=2^(#A*#B):=by
   have M:H⊆(O (A×ˢB)).filter λG=>Ab⊆gj A B G/\Bb⊆bj A B G:=by intro G hG;obtain⟨k,_,t,h3⟩:=J hG;exact Q ⟨k,t ▸ j8 _,h3 ▸ j8 _⟩
   exact (yd (qk M)).trans
    (bk aj ak l9 hv a3)
  have lv:o (Ab,Bb)⊆H.biUnion λG =>
   (q1 n).filter λP =>
    q4 P/\vf P A B C Z/\g1 P A B=G/\
    bw P A B f g j i d e G τ:=by
   intro P hP;obtain⟨af,k,t⟩:=J hP;obtain⟨_,lc,r,l7,ag⟩:=J af;exact qh ⟨g1 P A B,Q ⟨q9 (y9),l7,k,t⟩,Q ⟨ya,lc,r,rfl,ag⟩⟩
  have li:#w*#Ab+#b*#Bb+max #Ab #Bb*(49*n/10000)<=max #Ab #Bb*(80*n/1000):=by
   let T:=max #Ab #Bb;have k:#w*#Ab+#b*#Bb<=(#w+#b)*T:=by have ha:#w*#Ab<=#w*T:=ye (kp _ _);have hb:#b*#Bb<=#b*T:=ye (kq _ _);rw[add_mul];linarith only[ha,hb]
   have t:(#w+#b)*T+T*(49*n/10000)<=T*(80*n/1000):=by
    have h3:#w+#b+49*n/10000<=80*n/1000:=by omega
    calc (#w+#b)*T+T*(49*n/10000)=T*(#w+#b+49*n/10000):=by ring
     _<=T*(80*n/1000):=wy T h3
   dsimp only[T] at k t;linarith only[k,t]
  have a6:#(o (Ab,Bb))*2^(max #Ab #Bb*(49*n/10000))*(2^(#A*#B)*2^(max #Ab #Bb*(80*n/1000)))<=((n+1)^2*2^(n^2/4))*(2^(#A*#B)*2^(max #Ab #Bb*(80*n/1000))):=by
   have lk:#(o (Ab,Bb))*2^(#A*#B)<=#H*((n+1)^2*2^(n^2/4+#w*#Ab+#b*#Bb)):=by
    calc #(o (Ab,Bb))*2^(#A*#B)<=(∑G∈H,#((q1 n).filter λP =>
          q4 P/\vf P A B C Z/\g1 P A B=G/\
          bw P A B f g j i d e G τ))*
          2^(#A*#B):=
          yd ((qk lv).trans qq)
     _=∑G∈H,_*2^(#A*#B):=wi _ _ _
     _<=∑_G∈H,(n+1)^2*2^(n^2/4+#w*#Ab+#b*#Bb):=by
      apply qm;intro G hG;obtain⟨_,l7,k,t⟩:=J hG;have hl:=bz ai ho hp hr hs ht hu l1
       hv a3 aq hm l4 l7 (τ:=τ)
      refine hl.trans (le_of_eq ?_);dsimp only[w,b];rw[k,t]
     _=_:=by rw[qp,y7]
   calc #(o (Ab,Bb))*2^(max #Ab #Bb*(49*n/10000))*(2^(#A*#B)*2^(max #Ab #Bb*(80*n/1000)))=(#(o (Ab,Bb))*2^(#A*#B))*(2^(max #Ab #Bb*(49*n/10000))*2^(max #Ab #Bb*(80*n/1000))):=by ring
    _<=(#H*((n+1)^2*2^(n^2/4+#w*#Ab+#b*#Bb)))*(2^(max #Ab #Bb*(49*n/10000))*2^(max #Ab #Bb*(80*n/1000))):=yd lk
    _=(#H*2^(max #Ab #Bb*(80*n/1000)))*((n+1)^2*2^(n^2/4)*2^(#w*#Ab+#b*#Bb+max #Ab #Bb*(49*n/10000))):=by simp only[yf];ring
    _<=2^(#A*#B)*((n+1)^2*2^(n^2/4)*2^(max #Ab #Bb*(80*n/1000))):=wz le (ye (y8 li))
    _=_:=by ring
  exact zy a6 (by positivity)
 let p:=(O A×ˢO B).filter λab=>max #(ab.1) #(ab.2)<=n/100000;let E:=(O A×ˢO B).filter λab=>n/100000 < max #(ab.1) #(ab.2);have ll:lh⊆p.biUnion o∪E.biUnion o:=by
  intro P hP;let ab:=(gj A B (g1 P A B),bj A B (g1 P A B));have L:ab∈O A×ˢ(O B):=q7
   ⟨q9 (y9),q9 (y9)⟩
  have lm:P∈o ab:=Q ⟨hP,rfl,rfl⟩;by_cases hl:max #(ab.1) #(ab.2)<=n/100000
  . exact yb (qh ⟨ab,Q ⟨L,hl⟩,lm⟩)
  . exact yc (qh ⟨ab,Q ⟨L,by omega⟩,lm⟩)
 have hd:#p<=2^(38*n/100000+38):=by
  have M:p⊆v A×ˢv B:=λab L=>by
   obtain⟨ld,hl⟩:=J L;exact q7 ⟨Q ⟨(q6 ld).1,(kp _ _).trans hl⟩,Q ⟨(q6 ld).2,(kq _ _).trans hl⟩⟩
  calc #p<=#(v A)*#(v B):=(qk M).trans (by rw[qn])
   _<=2^(19*n/100000+19)*2^(19*n/100000+19):=wz (K A) (K B)
   _=2^(2*(19*n/100000+19)):=by rw[←yf,two_mul]
   _<=2^(38*n/100000+38):=y8 (by omega)
 have al:#(p.biUnion o)<=(n+1)^2*2^(38*n/100000+38)*2^(n^2/4):=by
  calc #(p.biUnion o)<=∑ab∈p,#(o ab):=qq
   _<=∑_ab∈p,(n+1)^2*2^(n^2/4):=qm λab L =>
    (zn _ (by positivity)).trans (Y ab (J L).1)
   _=#p*((n+1)^2*2^(n^2/4)):=by rw[qp,y7]
   _<=2^(38*n/100000+38)*((n+1)^2*2^(n^2/4)):=yd hd
   _=_:=by ring
 have am:#(E.biUnion o)<=(n+1)^2*2^(38*n/100000+38)*2^(n^2/4):=by
  have hw:#E<=2^(2*n):=by
   have M:E⊆O A×ˢ(O B):=y9
   calc #E<=2^#A*2^#B:=(qk M).trans (by rw[qn,qo,qo])
    _=2^(#A+#B):=by rw[←yf]
    _<=2^(2*n):=y8 (by omega)
  have hy:2*n<=(n/100000)*(49*n/10000):=by
   have k:10^5<=n/100000:=by omega
   have t:10^5*(49*n/10000)<=(n/100000)*(49*n/10000):=yd k;omega
  have lw:#(E.biUnion o)*2^(2*n)<=((n+1)^2*2^(n^2/4))*2^(2*n):=by
   calc #(E.biUnion o)*2^(2*n)<=(∑ab∈E,#(o ab))*2^(2*n):=yd qq
    _=∑ab∈E,#(o ab)*2^(2*n):=wi _ _ _
    _<=∑_ab∈E,(n+1)^2*2^(n^2/4):=by apply qm;intro ab L;obtain⟨ld,hgt⟩:=J L;have a7:2*n<=max #(ab.1) #(ab.2)*(49*n/10000):=hy.trans (yd (by omega));exact (ye (y8 a7)).trans (Y ab ld)
    _=#E*((n+1)^2*2^(n^2/4)):=by rw[qp,y7]
    _<=2^(2*n)*((n+1)^2*2^(n^2/4)):=yd hw
    _=_:=z3 _ _
  exact (zy lw (by positivity)).trans (by
   have k:1<=2^(38*n/100000+38):=k6 _ _ (by norm_num)
   calc (n+1)^2*2^(n^2/4)=(n+1)^2*1*2^(n^2/4):=by ring
    _<=(n+1)^2*2^(38*n/100000+38)*2^(n^2/4):=by gcongr)
 calc #lh<=#(p.biUnion o)+#(E.biUnion o):=(qk ll).trans (qr _ _)
  _<=_:=by linarith only[al,am]
let l0 (B:l n):=
 ((Bᶜ.powerset.filter λW=>#W<=7502*n/100000).biUnion λW =>
  (v W).biUnion λZ =>
   let C:=W\Z
   (yo:Finset ({c:Fin n // c∈C}->Fin 3)).biUnion λfC =>
    (yo:Finset ({z:Fin n // z∈Z}->Fin 9)).image λgZ =>
     let A:=Bᶜ \ W;let f:=C.filter λc=>∃u:c∈C,fC ⟨c,u⟩=0;let g:=C.filter λc=>∃u:c∈C,fC ⟨c,u⟩=1;let j:=C.filter λc=>∃u:c∈C,fC ⟨c,u⟩=2;let i:=Z.filter λz=>∃m:z∈Z,gZ ⟨z,m⟩=0;let d:=Z.filter λz=>∃m:z∈Z,1<=(gZ ⟨z,m⟩).val/\(gZ ⟨z,m⟩).val<=4;let e:=Z.filter λz=>∃m:z∈Z,5<=(gZ ⟨z,m⟩).val;let τ : Fin n->Fin 4:=λz =>
      if m:z∈Z then if h4:(gZ ⟨z,m⟩).val<=4 then ⟨(gZ ⟨z,m⟩).val-1,by omega⟩
       else ⟨(gZ ⟨z,m⟩).val-5,by have:=(gZ ⟨z,m⟩).isLt;omega⟩
      else 0
     ((A,f,g,j),(i,d,e,τ)))
let D (B:l n):=(l0 B).filter λq =>
 let A:=q.1.1;let f:=q.1.2.1;let g:=q.1.2.2.1;let j:=q.1.2.2.2;let i:=q.2.1;let d:=q.2.2.1;let e:=q.2.2.2.1
 Disjoint f g/\Disjoint f j/\Disjoint g j/\
 Disjoint d e/\Disjoint d i/\Disjoint e i/\
 Disjoint (f∪g∪j) (i∪d∪e)/\
 435*n/1000 < #A/\#A+#B+#(f∪g∪j)+#(i∪d∪e)=n/\
 #(i∪d∪e)<=n/100000
have V:∀B∈F,#(D B)<=2^(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000)):=by
 intro B hB;have a8:=(J hB).2;have a9:#Bᶜ=n-#B:=by rw[jl,wt]
 have lf:#(Bᶜ.powerset.filter λW=>#W<=7502*n/100000)<=2^(34*n/100+5):=by
  have M:(Bᶜ.powerset.filter λW=>#W<=7502*n/100000)⊆(Bᶜ.powerset.filter λW=>#W<=#Bᶜ / 6):=λW hW =>
   Q ⟨(J hW).1,by have:=(J hW).2;omega⟩
  have k:#(Bᶜ.powerset.filter λW=>#W<=7502*n/100000)<=2^(4*#Bᶜ / 6+4):=(qk M).trans (by rw[om];exact oh #Bᶜ);exact k.trans (y8 (by omega))
 calc #(D B)<=#(l0 B):=wk _ _
  _<=∑W∈Bᶜ.powerset.filter (λW=>#W<=7502*n/100000),∑Z∈v W,∑_fC : {c:Fin n // c∈W\Z}->Fin 3,#(yo:Finset ({z:Fin n // z∈Z}->Fin 9)):=by refine qq.trans (qm λW _=>?_);refine qq.trans (qm λZ _=>?_);exact qq.trans (qm λ_ _=>j7)
  _<=∑W∈Bᶜ.powerset.filter (λW=>#W<=7502*n/100000),∑_Z∈v W,2^(121*n/1000+8)*2^(4*(n/100000)):=by
   apply qm;intro W hW;have aa:#W<=7502*n/100000:=(J hW).2;apply qm;intro Z hZ;have l4:#Z<=n/100000:=(J hZ).2;rw[qp,y7,wq,wq,jn,jn,wt,wt,zl,zl];have ax:#(W\Z)<=7502*n/100000:=(qk w3).trans aa;have an:3^#(W\Z)<=2^(121*n/1000+8):=(bs #(W\Z)).trans (y8 (by omega));have ao:9^#Z<=2^(4*(n/100000)):=by
    calc 9^#Z<=(2^4)^#Z:=y1 (by norm_num) _
     _=2^(4*#Z):=by rw[←yg]
     _<=2^(4*(n/100000)):=y8 (by omega)
   exact wz an ao
  _<=#(Bᶜ.powerset.filter λW=>#W<=7502*n/100000)*(2^(19*n/100000+19)*(2^(121*n/1000+8)*2^(4*(n/100000)))):=by
   calc _=∑W∈Bᶜ.powerset.filter (λW=>#W<=7502*n/100000),#(v W)*(2^(121*n/1000+8)*2^(4*(n/100000))):=wj rfl λ_ _=>by rw[qp,y7]
    _<=∑_W∈Bᶜ.powerset.filter (λW=>#W<=7502*n/100000),2^(19*n/100000+19)*(2^(121*n/1000+8)*2^(4*(n/100000))):=qm λW _=>yd (K W)
    _=_:=by rw[qp,y7]
  _<=2^(34*n/100+5)*(2^(19*n/100000+19)*(2^(121*n/1000+8)*2^(4*(n/100000)))):=yd lf
  _=2^(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000)):=by simp only[yf];ring
let he (B:l n) (q:(l n × l n × l n × l n)×
 (l n × l n × l n × (Fin n->Fin 4))):=
 let A:=q.1.1;let f:=q.1.2.1;let g:=q.1.2.2.1;let j:=q.1.2.2.2;let i:=q.2.1;let d:=q.2.2.1;let e:=q.2.2.2.1;let τ:=q.2.2.2.2;let C:=f∪g∪j;let Z:=i∪d∪e
 (q1 n).filter λP =>
  let I:=g1 P A B
  q4 P/\vf P A B C Z/\¬g8 A B I U/\
  bw P A B f g j i d e I τ
have ac:((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\¬g8 A B (g1 P A B) U)⊆
 F.biUnion λB=>(D B).biUnion (he B):=by
 intro P hP;obtain⟨_,lc,A,B,C,Z,r,hv,lt⟩:=J hP;let I:=g1 P A B;let la:=gj A B I;let hn:=bj A B I;let W:=C∪Z;have hh:Disjoint Z (A∪B∪C):=by rw[r.2.1];exact k4
 have l1:Disjoint C Z:=(jh.mp hh).2.symm;have hm:#A+#B+#C+#Z=n:=by
  have k:#(A∪B∪C)+#Z=n:=by rw[r.2.1,jm,wt]
  have t:#(A∪B∪C)=#A+#B+#C:=by rw[qs (jg.mpr ⟨r.1.2.2.1,r.1.2.1⟩),qs r.1.1]
  omega
 have ln:W⊆Bᶜ:=λx hx=>by
  rw[qx];intro a4;rcases qc hx with ar|as
  . exact qv.mp r.1.2.1 a4 ar
  . exact qv.mp hh as (yb (yc a4))
 have lx:#W<=7502*n/100000:=by
  have hWc:#W=#C+#Z:=qs l1
  have:=r.2.2.1;have:=r.2.2.2.1;omega
 have ly:W\Z=C:=jk l1;have lb:Bᶜ \ W=A:=by
  ext x;simp only[W,wd,qx,wf,ku];constructor
  . intro⟨hB,hC,hZ⟩;rw[r.2.1,qx,wf,wf] at hZ;push Not at hZ;rcases hZ with (hA|au)|av
    . exact hA
    . exact yj au hB
    . exact yj av hC
  . intro lu;exact⟨λh=>qv.mp r.1.1 lu h,λh=>qv.mp r.1.2.2.1 lu h,λh=>qv.mp hh h (yb (yb lu))⟩
 let fC : {c:Fin n // c∈W\Z}->Fin 3:=λc =>
  if (B.filter λy=>P y c.1=true)⊆hn then 1
  else if (A.filter λa=>P a c.1=false)⊆la then 0
  else 2
 let gZ : {z:Fin n // z∈Z}->Fin 9:=λz =>
  if bm B hn (gv P A B C z.1) then ⟨5+(gv P A B C z.1).1.val,by have:=(gv P A B C z.1).1.isLt;omega⟩
  else if bn A B la hn (gv P A B C z.1) then ⟨1+(gv P A B C z.1).1.val,by have:=(gv P A B C z.1).1.isLt;omega⟩
  else 0
 let f:=(W\Z).filter λc=>∃u:c∈W\Z,fC ⟨c,u⟩=0;let g:=(W\Z).filter λc=>∃u:c∈W\Z,fC ⟨c,u⟩=1;let j:=(W\Z).filter λc=>∃u:c∈W\Z,fC ⟨c,u⟩=2;let i:=Z.filter λz=>∃m:z∈Z,gZ ⟨z,m⟩=0;let d:=Z.filter λz=>∃m:z∈Z,1<=(gZ ⟨z,m⟩).val/\(gZ ⟨z,m⟩).val<=4;let e:=Z.filter λz=>∃m:z∈Z,5<=(gZ ⟨z,m⟩).val;let τ : Fin n->Fin 4:=λz =>
  if m:z∈Z then if h4:(gZ ⟨z,m⟩).val<=4 then ⟨(gZ ⟨z,m⟩).val-1,by omega⟩
   else ⟨(gZ ⟨z,m⟩).val-5,by have:=(gZ ⟨z,m⟩).isLt;omega⟩
  else 0
 have l2:f∪g∪j=C:=by
  rw[←ly];ext c;simp only[f,g,j,wf,wa];constructor
  . rintro ((⟨u,_⟩|⟨u,_⟩)|⟨u,_⟩)<;>exact u
  . intro u;have ap:=(fC ⟨c,u⟩).isLt;by_cases h0:fC ⟨c,u⟩=0
    . exact yh (yh ⟨u,u,h0⟩)
    . by_cases k:fC ⟨c,u⟩=1
      . exact yh (yi ⟨u,u,k⟩)
      . exact yi ⟨u,u,by ext;simp only[Fin.val_two];have h0':(fC ⟨c,u⟩).val≠0:=λh=>h0 (Fin.ext h);have h1':(fC ⟨c,u⟩).val≠1:=λh=>k (Fin.ext h);omega⟩
 have l3:i∪d∪e=Z:=by
  ext z;simp only[i,d,e,wf,wa];constructor
  . rintro ((⟨m,_⟩|⟨m,_⟩)|⟨m,_⟩)<;>exact m
  . intro m;by_cases h0:gZ ⟨z,m⟩=0
    . exact yh (yh ⟨m,m,h0⟩)
    . have h0':(gZ ⟨z,m⟩).val≠0:=λh=>h0 (Fin.ext h);by_cases h4:(gZ ⟨z,m⟩).val<=4
      . exact yh (yi ⟨m,m,by omega,h4⟩)
      . exact yi ⟨m,m,by omega⟩
 have ho:Disjoint f g:=by rw[qv];intro c k t;obtain⟨_,u,e1⟩:=J k;obtain⟨_,_,e2⟩:=J t;rw[e1] at e2;exact yj e2 (by decide)
 have hp:Disjoint f j:=by rw[qv];intro c k t;obtain⟨_,u,e1⟩:=J k;obtain⟨_,_,e2⟩:=J t;rw[e1] at e2;exact yj e2 (by decide)
 have hr:Disjoint g j:=by rw[qv];intro c k t;obtain⟨_,u,e1⟩:=J k;obtain⟨_,_,e2⟩:=J t;rw[e1] at e2;exact yj e2 (by decide)
 have hs:Disjoint d e:=by rw[qv];intro z k t;obtain⟨_,m,e1⟩:=J k;obtain⟨_,_,e2⟩:=J t;omega
 have ht:Disjoint d i:=by rw[qv];intro z k t;obtain⟨_,m,e1⟩:=J k;obtain⟨_,_,e2⟩:=J t;rw[e2] at e1;simp at e1
 have hu:Disjoint e i:=by rw[qv];intro z k t;obtain⟨_,m,e1⟩:=J k;obtain⟨_,_,e2⟩:=J t;rw[e2] at e1;simp at e1
 refine qh ⟨B,Q ⟨q9 (w2 _),r.2.2.2.1,r.2.2.2.2.1⟩,qh ⟨((Bᶜ \ W,f,g,j),(i,d,e,τ)),?_,?_⟩⟩
 . refine Q ⟨?_,by dsimp only;rw[lb,l2,l3];exact⟨ho,hp,hr,hs,ht,hu,l1,hv,hm,r.2.2.1⟩⟩
   exact qh ⟨W,Q ⟨q9 ln,lx⟩,qh ⟨Z,Q ⟨q9 wn,r.2.2.1⟩,qh ⟨fC,ya,qj ⟨gZ,ya,rfl⟩⟩⟩⟩
 . refine Q ⟨ya,?_⟩;dsimp only[bw];rw[lb,l2,l3];refine⟨lc,r,lt,⟨?_,?_,?_,?_,?_,?_⟩⟩
   . intro c u;obtain⟨_,a5,N⟩:=J u;dsimp only[fC] at N;split_ifs at N with k t
     . exact k
     . exact yj N (by decide)
     . exact yj N (by decide)
   . intro c u;obtain⟨_,a5,N⟩:=J u;dsimp only[fC] at N;split_ifs at N with k t
     . exact yj N (by decide)
     . exact⟨k,t⟩
     . exact yj N (by decide)
   . intro c u;obtain⟨_,a5,N⟩:=J u;dsimp only[fC] at N;split_ifs at N with k t
     . exact yj N (by decide)
     . exact yj N (by decide)
     . exact⟨k,t⟩
   . intro z m;obtain⟨hi,_,R⟩:=J m;dsimp only[gZ] at R;split_ifs at R with t k
     . refine⟨t,?_⟩;have lq:(gZ ⟨z,hi⟩).val=5+(gv P A B C z).1.val:=by
        dsimp only[gZ];rw[if_pos t]
       ext;dsimp only[τ];rw[dif_pos hi,dif_neg (by omega)];simp only[lq];omega
     . simp only at R;have:=(gv P A B C z).1.isLt;omega
     . simp only[Fin.val_zero] at R;omega
   . intro z m;obtain⟨hi,_,R⟩:=J m;dsimp only[gZ] at R;split_ifs at R with t k
     . simp only at R;omega
     . refine⟨k,?_⟩;have lq:(gZ ⟨z,hi⟩).val=1+(gv P A B C z).1.val:=by
        dsimp only[gZ];rw[if_neg t,if_pos k]
       have ap:=(gv P A B C z).1.isLt
       ext;dsimp only[τ];rw[dif_pos hi,dif_pos (by omega)];simp only[lq];omega
     . simp only[Fin.val_zero] at R;omega
   . intro z m;obtain⟨hi,_,R⟩:=J m;dsimp only[gZ] at R;split_ifs at R with t k
     . have:=yk Fin.val R;simp only[Fin.val_zero] at this;omega
     . have:=yk Fin.val R;simp only[Fin.val_zero] at this;omega
     . exact⟨bp (gw lc r hi),t,k⟩
have hk:#F<=2^n:=(wk _ _).trans (by rw[qo,wq,wt]);let S:=(q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\¬g8 A B (g1 P A B) U
have l5:#S*(n+1)*2^(n/1000)<=2^(n^2/4+3*n/2):=by
 have l6:n+(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000))+1+3*(n/100000)+(38*n/100000+38)+n/1000<=3*n/2:=by omega
 have lz:#S<=2^n*2^(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000))*(2*(n+1)^2*2^(38*n/100000+38)*2^(n^2/4)):=by
  calc #S<=∑B∈F,#((D B).biUnion (he B)):=(qk ac).trans qq
   _<=∑B∈F,∑q∈D B,#(he B q):=qm λ_ _=>qq
   _<=∑B∈F,∑_q∈D B,(2*(n+1)^2*2^(38*n/100000+38)*2^(n^2/4)):=by apply qm;intro B hB;have l9:=(J hB).2;apply qm;intro⟨⟨A,f,g,j⟩,⟨i,d,e,τ⟩⟩ hq;obtain⟨_,k,t,h3,h4,h5,h6,h7,h8,h9,aw⟩:=J hq;exact hj A B f g j i d e τ k t h3 h4 h5 h6 h7 h8 l9.1 l9.2 h9 aw
   _=∑B∈F,#(D B)*(2*(n+1)^2*2^(38*n/100000+38)*2^(n^2/4)):=wj rfl λ_ _=>by rw[qp,y7]
   _<=∑_B∈F,2^(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000))*(2*(n+1)^2*2^(38*n/100000+38)*2^(n^2/4)):=qm λB hB=>yd (V B hB)
   _=#F*_:=by rw[qp,y7]
   _<=2^n*(2^(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000))*(2*(n+1)^2*2^(38*n/100000+38)*2^(n^2/4))):=yd hk
   _=_:=by ring
 calc #S*(n+1)*2^(n/1000)<=(2^n*2^(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000))*(2*(2^(n/100000))^2*2^(38*n/100000+38)*2^(n^2/4)))*2^(n/100000)*2^(n/1000):=by have k:=wz (wz lz lg) (le_refl (2^(n/1000)));exact k.trans (by gcongr)
  _=2^(n^2/4+(n+(34*n/100+5+(19*n/100000+19)+(121*n/1000+8)+4*(n/100000))+1+3*(n/100000)+(38*n/100000+38)+n/1000)):=by
   rw[show 3*(n/100000)=n/100000+n/100000+n/100000 by ring]
   simp only[yf,pow_one,sq];ring
  _<=2^(n^2/4+3*n/2):=y8 (za l6 _)
have a0:(#S*2^(n/1000)*(n+1))^4<=((n+1)*q5 n)^4:=by
 have a1:4*(n^2/4+3*n/2)<=n^2+6*n:=by omega
 calc (#S*2^(n/1000)*(n+1))^4=(#S*(n+1)*2^(n/1000))^4:=by ring
  _<=(2^(n^2/4+3*n/2))^4:=y1 l5 4
  _=2^(4*(n^2/4+3*n/2)):=by rw[←yg,z3]
  _<=2^(n^2+6*n):=y8 a1
  _<=((n+1)*q5 n)^4:=kw n
have ad:(n+1)*(#S*2^(n/1000))<=(n+1)*q5 n:=by have k:=le_of_pow_le_pow_left₀ (by norm_num:4≠0) (zo _) a0;linarith only[k]
exact Nat.le_of_mul_le_mul_left ad (Nat.succ_pos n)}
open Classical in
lemma f1 : ∀ᶠ n:ℕ in Filter.atTop,#((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\(435*n/1000 < #A\/435*n/1000 < #C))*2^(n/1000)<=
 4*q5 n:=by{
filter_upwards [bi,f0] with n hA hB
classical
let g:=55*n/10000;let SA:=(q1 n).filter λP =>
 q4 P/\∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A
let SC:=(q1 n).filter λP =>
 q4 P/\∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #C
have i:#SA*2^(n/1000)<=2*q5 n:=by
 have q:SA ⊆((q1 n).filter λP =>
  q4 P/\∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\g8 A B (g1 P A B) g)∪
  ((q1 n).filter λP =>
   q4 P/\∃A B C Z:l n,vf P A B C Z/\435*n/1000 < #A/\¬g8 A B (g1 P A B) g):=by
  intro P m;obtain⟨_,e,A,B,C,Z,d,o⟩:=J m;by_cases j:g8 A B (g1 P A B) g
  . exact yb (Q ⟨ya,e,A,B,C,Z,d,o,j⟩)
  . exact yc (Q ⟨ya,e,A,B,C,Z,d,o,j⟩)
 have r:=(qk q).trans (qr _ _);have k:=wx (2^(n/1000)) r;rw[add_mul] at k;linarith only[k,hA,hB]
have f:#SC<=#SA:=by
 refine qy ow ?_ ?_
 . intro P m;obtain⟨_,e,A,B,C,Z,d,u⟩:=J m;exact Q ⟨ya,oy e,C,B,A,Z,g0 d,u⟩
 . intro P1 _ P2 _ v;rw[←ox P1,←ox P2,v]
have t:((q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\(435*n/1000 < #A\/435*n/1000 < #C))⊆SA∪SC:=by
 intro P m;obtain⟨_,e,A,B,C,Z,d,w⟩:=J m;rcases w with x|y
 . exact yb (Q ⟨ya,e,A,B,C,Z,d,x⟩)
 . exact yc (Q ⟨ya,e,A,B,C,Z,d,y⟩)
have r:=(qk t).trans (qr SA SC);have k:=wx (2^(n/1000)) (r.trans (za f #SA));rw[add_mul] at k;linarith only[k,i]}
open Classical in
lemma f2 : ∀g:ℝ,0 < g->∀ᶠ n:ℕ in Filter.atTop,(#((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C Z:l n,vf P A B C Z):ℝ)<=
 g*(q5 n:ℝ):=by{
intro g hε;have k:∀ᶠ n:ℕ in Filter.atTop,(8:ℝ)/ g<=(2^(n/10000):ℝ):=by
 have D:Tendsto (λn:ℕ=>((2:ℝ)^(n/10000))) atTop atTop:=(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ) < 2)).comp
  (tendsto_atTop_atTop.mpr λb=>⟨b*10000,λn hn=>by omega⟩)
 exact (tendsto_atTop.mp D) (8/g)
filter_upwards [g7,gi,gq,bf,f1,k] with n hR0 hRI1 hRI2 hRI3 hRII hbig
classical
let s:=4*n/1000;let S0:=(q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C:l n,vf P A B C ∅/\#A<=435*n/1000/\#C<=435*n/1000
let f:=(q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\g9 A B C (g1 P A B) (g2 P B C) s
let i:=(q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\3*n/1000<=#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C))
let r:=(q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\#A<=435*n/1000/\#C<=435*n/1000/\1<=#Z/\¬g9 A B C (g1 P A B) (g2 P B C) s/\#(gj A B (g1 P A B))+#(gl A B C (g1 P A B) (g2 P B C))+#(gk B C (g2 P B C)) < 3*n/1000
let t:=(q1 n).filter λP =>
 q4 P/\
 ∃A B C Z:l n,vf P A B C Z/\(435*n/1000 < #A\/435*n/1000 < #C)
have a:((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C Z:l n,vf P A B C Z)⊆S0∪f∪i∪r∪t:=by
 intro P K;obtain⟨_,j,w,A,B,C,Z,e⟩:=J K;by_cases d:435*n/1000 < #A\/435*n/1000 < #C
 . exact yc (Q ⟨ya,j,A,B,C,Z,e,d⟩)
 . push Not at d;by_cases E:#Z=0
   . have F:Z=∅:=jy.mp E;exact yb (yb (yb (yb
      (Q ⟨ya,j,w,A,B,C,F ▸ e,d.1,d.2⟩))))
   . have u:1<=#Z:=by omega
     by_cases m:g9 A B C (g1 P A B) (g2 P B C) s
     . exact yb (yb (yb (yc
        (Q ⟨ya,j,A,B,C,Z,e,d.1,d.2,u,m⟩))))
     . by_cases x:3*n/1000<=#(gj A B (g1 P A B))+
        #(gl A B C (g1 P A B) (g2 P B C))+
        #(gk B C (g2 P B C))
       . exact yb (yb (yc
          (Q ⟨ya,j,A,B,C,Z,e,d.1,d.2,u,m,x⟩)))
       . exact yb (yc
          (Q ⟨ya,j,A,B,C,Z,e,d.1,d.2,u,m,by omega⟩))
have o:#((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C Z:l n,vf P A B C Z)<=
 #S0+#f+#i+#r+#t:=by
 have D:=(qk a).trans (qr _ _);have L:=qr (S0∪f∪i) r;have M:=qr (S0∪f) i;have N:=qr S0 f;omega
have v:2^(n/10000)<=2^(n/100):=y8 (by omega);have G:2^(n/10000)<=2^(n/1000):=y8 (by omega);have c:#((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C Z:l n,vf P A B C Z)*2^(n/10000)<=
 8*q5 n:=by
 have h0':#S0*2^(n/10000)<=q5 n:=(ye v).trans hR0;have h1':#f*2^(n/10000)<=q5 n:=(ye v).trans hRI1;have h2':#i*2^(n/10000)<=q5 n:=(ye v).trans hRI2;have h3':#r*2^(n/10000)<=q5 n:=hRI3;have h4':#t*2^(n/10000)<=4*q5 n:=(ye G).trans hRII;have H:=wx (2^(n/10000)) o;simp only[add_mul] at H;omega
have y:(#((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C Z:l n,vf P A B C Z):ℝ)*((2:ℝ)^(n/10000))<=
 8*(q5 n:ℝ):=by exact_mod_cast c
have z:(0:ℝ) < (2:ℝ)^(n/10000):=by positivity
have q:(0:ℝ)<=(q5 n:ℝ):=Nat.cast_nonneg _;have I:(8:ℝ)<=g*(2:ℝ)^(n/10000):=by
 have:=(kj hε).mp hbig;linarith only[this]
have p:(#((q1 n).filter λP =>
 q4 P/\¬ot P/\
 ∃A B C Z:l n,vf P A B C Z):ℝ)*((2:ℝ)^(n/10000))<=
 (g*(q5 n:ℝ))*((2:ℝ)^(n/10000)):=by
 calc _<=8*(q5 n:ℝ):=y
  _<=(g*(2:ℝ)^(n/10000))*(q5 n:ℝ):=mul_le_mul_of_nonneg_right I q
  _=(g*(q5 n:ℝ))*((2:ℝ)^(n/10000)):=by ring
exact zy p z}
lemma kleitman_rothschild_tendsto_one:OMA.R_mo_491212_R1.H2:=by{
classical
rw[OMA.R_mo_491212_R1.H2,Metric.tendsto_atTop];intro e hε;have hε2 : 0 < e/2:=half_pos hε;have hε4 : 0 < e/4:=by linarith
have r:=d7 (e/2) hε2;have t:=vi (e/4) hε4;have m:=f2 (e/4) hε4;have k:∀ᶠ n:ℕ in atTop,1-e/2<=(partialOrderCount n:ℝ)/ (q5 n:ℝ)/\(#((q1 n).filter λP =>
 q4 P/\¬∃A B C Z,vf P A B C Z):ℝ)<=
 (e/4)*(q5 n:ℝ)/\
 (#((q1 n).filter λP =>
  q4 P/\¬ot P/\
  ∃A B C Z:l n,vf P A B C Z):ℝ)<=
  (e/4)*(q5 n:ℝ):=by
 filter_upwards [r,t,m] with n w x y
 exact⟨w,x,y⟩
rw[Filter.eventually_atTop] at k;obtain⟨N,b⟩:=k;refine⟨N,λn hn=>?_⟩;obtain⟨w,x,y⟩:=b n hn;have f:partialOrderCount n=#((q1 n).filter q4):=by unfold partialOrderCount;rw[Nat.card_eq_fintype_card,Fintype.card_subtype]
have u:(q1 n).filter q4 ⊆((q1 n).filter λP=>ot P)∪((q1 n).filter λP =>
 q4 P/\¬∃A B C Z,vf P A B C Z)∪
 ((q1 n).filter λP =>
  q4 P/\¬ot P/\
  ∃A B C Z:l n,vf P A B C Z):=by
 intro P c;have o:q4 P:=(J c).2;by_cases q:ot P
 . exact yb (yb (Q ⟨ya,q⟩))
 . by_cases d:∃A B C Z:l n,vf P A B C Z
   . exact yc (Q ⟨ya,o,q,d⟩)
   . exact yb (yc (Q ⟨ya,o,d⟩))
have g:partialOrderCount n <=#((q1 n).filter λP=>ot P)+#((q1 n).filter λP =>
 q4 P/\¬∃A B C Z,vf P A B C Z)+
 #((q1 n).filter λP =>
  q4 P/\¬ot P/\
  ∃A B C Z:l n,vf P A B C Z):=by
 rw[f];have p:=(qk u).trans (qr _ _);have D:=qr
  ((q1 n).filter λP=>ot P)
  ((q1 n).filter λP =>
   q4 P/\¬∃A B C Z,vf P A B C Z)
 omega
have i:(#((q1 n).filter λP=>ot P):ℝ)<=(q5 n:ℝ):=by exact_mod_cast ou n
have j:(partialOrderCount n:ℝ)<=(1+e/2)*(q5 n:ℝ):=by
 have z:(partialOrderCount n:ℝ)<=(#((q1 n).filter λP=>ot P):ℝ)+(#((q1 n).filter λP =>
  q4 P/\¬∃A B C Z,vf P A B C Z):ℝ)+
  (#((q1 n).filter λP =>
   q4 P/\¬ot P/\
   ∃A B C Z:l n,vf P A B C Z):ℝ):=by
  exact_mod_cast g
 linarith only[z,i,x,y]
have v:(0:ℝ) < (q5 n:ℝ):=by exact_mod_cast kv n
have a:(partialOrderCount n:ℝ)/ (q5 n:ℝ)<=1+e/2:=(kj v).mpr j;rw[Real.dist_eq,abs_lt];constructor<;>linarith only[w,a,hε]}
end OMA.P_mo_491212_R1_H2
theorem OMA.solution : OMA.R_mo_491212_R1.H2 :=
  OMA.P_mo_491212_R1_H2.kleitman_rothschild_tendsto_one
