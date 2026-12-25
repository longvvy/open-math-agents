-- Credit: @longvvy
import OMAReductions.R_wp_chern_s_conjecture_affine_geometry_R1
section ChernProof
noncomputable section
open scoped BigOperators Classical Topology Manifold ContDiff
open AlgebraicTopology CategoryTheory CategoryTheory.Limits OMA.S_wp_chern_s_conjecture_affine_geometry
open Finset (card_attach card_eq_zero card_erase_of_mem card_le_card card_lt_card card_pos card_range coe_subset erase_subset exists_max_image filter_subset induction_on inf'_le insert_erase le_sup lt_inf'_iff mem_attach mem_coe mem_insert_of_mem mem_insert_self mem_inter mem_of_mem_erase mem_powerset mem_sigma mul_sum notMem_empty range_mono smul_sum sum_attach sum_bij sum_coe_sort sum_comm sum_div sum_empty sum_eq_single sum_eq_zero sum_filter_add_sum_filter_not sum_image sum_insert sum_ite sum_lt_sum sum_mul sum_neg_distrib sum_nonneg sum_range_succ sum_smul sum_subset sup'_le_iff)
open Set (Ioo image_mono mem_range_self)
open Metric (ball ball_mem_nhds closedBall isOpen_ball mem_ball_self)
open LinearMap (comp_assoc ker_zero pi_apply proj_apply range_zero toMatrix_apply trace_conj trace_eq_matrix_trace)
open Submodule (ker_mkQ liftQ mapQ mkQ orthogonal_orthogonal)
open Finsupp (basisSingleOne finsetSum_apply lmapDomain lmapDomain_apply lsum mapDomain_injective mapDomain_single mem_support_iff smul_single support_single_subset support_smul uniqueOfLeft)
open ContinuousLinearMap (prod_apply)
open Filter (inter_mem mem_prod_iff)
open Function (bijective_id injective_id iterate_zero leftInverse_invFun)
open Int (ceil_eq_iff le_add_one)
open Fin (cases coe_castPred cons cons_succ le_iff_val_le_val val_castSucc val_succ val_zero)
open Equiv (sum_comp)
open LinearEquiv (apply_symm_apply conj_apply ofFinrankEq)
open Fintype (card_coe mem_piFinset piFinset)
open Finsupp (single)
open Set (Icc)
open LinearMap (ker range)
open Module (finrank)
open Function (Bijective Surjective)
open ComplexShape (down)
open Finset (not_nonempty_iff_eq_empty sum_const_zero univ)
open Subtype (val)
open Submodule (mem_top)
open OpenPartialHomeomorph (trans_apply)
open Real (sqrt)
abbrev J:=ℝ
abbrev Q0:=ℚ
abbrev O:=Model
abbrev TS:=TopologicalSpace
abbrev OPH:=OpenPartialHomeomorph
abbrev SS:=Subsingleton
abbrev ACG:=AddCommGroup
abbrev uI:=unitInterval
abbrev Fs:=Finset
abbrev Ne0:=Nonempty
abbrev CCp:=_root_.ConnectedComponents
abbrev Hq0:=ContinuousMap.HomotopyEquiv
abbrev MF:=Module.Finite
abbrev frg:=Finset.range
abbrev cI:=ContinuousMap.id
abbrev cmC:=ContinuousMap.const
abbrev lTr:=LinearMap.trace
abbrev eE:=EuclideanSpace.equiv
abbrev sRg {α:Sort*} {β:Type*} (f:α->β):Set β:=Set.range f
abbrev cMk {X:Type*} [TS X] (x:X):=ConnectedComponents.mk x
abbrev chM (n:ℕ) {M:Type*} [TS M] [ChartedSpace (Model n) M]:M->OPH M (Model n):=chartAt (Model n)
abbrev cMs (n:ℕ) {M:Type*} [TS M] [ChartedSpace (Model n) M] (q:M):OPH (Model n) M:=(chartAt (Model n) q).symm
abbrev InvAff (n:ℕ) (M:Type) [TS M] [ChartedSpace (Model n) M] (S:AffineSubspace ℝ (Model n)):Prop:=∀p q:M,let e:=(chartAt (Model n) p).symm.trans (chartAt (Model n) q);∀x∈e.source,∃U:Set (Model n),IsOpen U/\x∈U/\U⊆e.source/\∃a:Model n ≃ᵃ[ℝ] Model n,Set.EqOn e a U/\a '' (S:Set (Model n))=S
abbrev cc {α:Sort*} {p:α->Prop} (h:∃x,p x):α:=Classical.choose h
abbrev Ht0 {X Y:Type*} [TS X] [TS Y] (f g:C(X,Y)):=ContinuousMap.Homotopy f g
abbrev CA {X Y:Type*} [TS X] [TS Y] (f:X->Y) (x:X):=ContinuousAt f x
abbrev ICp {X:Type*} [TS X] (s:Set X):=IsCompact s
abbrev iO {X:Type*} [TS X] (s:Set X):=IsOpen s
abbrev CDO (𝕜:Type*) [NontriviallyNormedField 𝕜] {E F:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n:WithTop ℕ∞) (f:E->F) (s:Set E):=ContDiffOn 𝕜 n f s
abbrev CDA (𝕜:Type*) [NontriviallyNormedField 𝕜] {E F:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n:WithTop ℕ∞) (f:E->F) (x:E):=ContDiffAt 𝕜 n f x
abbrev DA (𝕜:Type*) [NontriviallyNormedField 𝕜] {E F:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f:E->F) (x:E):=DifferentiableAt 𝕜 f x
abbrev HD {𝕜:Type*} [NontriviallyNormedField 𝕜] {F:Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f:𝕜->F) (f':F) (x:𝕜):=HasDerivAt f f' x
abbrev lI {R M₁:Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]:M₁ →ₗ[R] M₁:=LinearMap.id
abbrev leB {R M₁ M₂:Type*} [Semiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂] (f:M₁ →ₗ[R] M₂) (hf:Function.Bijective f):=LinearEquiv.ofBijective f hf
abbrev lsr {R M₁ M₂:Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂] (f:M₁ →ₗ[R] R) (x:M₂):=LinearMap.smulRight f x
lemma ccs {α:Sort*} {p:α->Prop} (h:∃x,p x):p (cc h):=Classical.choose_spec h
alias se:=Subtype.ext
alias sse:=Subsingleton.elim
alias ca:=congr_arg
alias ccf:=Fintype.card_fin
alias fbic:=Fintype.bijective_iff_injective_and_card
alias csv:=continuous_subtype_val
alias cc0:=continuous_const
alias cf1:=continuous_fst
alias cf2:=continuous_snd
alias cid:=continuous_id
alias csm:=Continuous.subtype_mk
alias ick:=isCompact_iff_compactSpace
alias cA0:=continuousAt_const
alias mcs:=mem_chart_source
alias cir:=continuous_induced_rng
lemma lca {R M₁ M₂ M₃:Type*} [Semiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃] (f:M₂ →ₗ[R] M₃) (g:M₁ →ₗ[R] M₂) (x:M₁):(f.comp g) x=f (g x):=rfl
alias lcf:=LinearMap.congr_fun
alias lia:=LinearMap.id_apply
alias lza:=LinearMap.zero_apply
alias lEx:=LinearMap.ext
lemma clca {R M₁ M₂ M₃:Type*} [Semiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃] [TS M₁] [TS M₂] [TS M₃] (f:M₂ →L[R] M₃) (g:M₁ →L[R] M₂) (x:M₁):(f.comp g) x=f (g x):=rfl
alias lsa:=Finsupp.lsingle_apply
alias sra:=LinearMap.smulRight_apply
alias smq:=Submodule.mkQ_surjective
alias qmk:=Submodule.Quotient.mk_eq_zero
alias mu:=Finset.mem_univ
alias smu:=Set.mem_univ
alias mfl:=Finset.mem_filter
alias mim:=Finset.mem_image
alias miom:=Finset.mem_image_of_mem
alias mer:=Finset.mem_erase
alias mbu:=Finset.mem_biUnion
alias fisi:=Finset.image_subset_image
alias miU:=Set.mem_iUnion
alias miU2:=Set.mem_iUnion₂
alias fsc:=Finset.sum_congr
alias fsa:=Finsupp.single_apply
alias mds:=Finsupp.mapDomain_support
alias mmb:=Metric.mem_ball
alias mob:=Metric.isOpen_ball
alias bsb:=Metric.ball_subset_ball
alias bscb:=Metric.ball_subset_closedBall
alias nn:=norm_nonneg
alias dEq:=dist_eq_norm
alias mlr:=mul_le_mul_of_nonneg_right
alias mll:=mul_le_mul_of_nonneg_left
alias zs:=zero_smul
alias os:=one_smul
alias az:=add_zero
alias zA:=zero_add
alias sS:=sub_self
alias sZ:=sub_zero
alias mO:=mul_one
alias oM:=one_mul
alias mZ:=mul_zero
alias zM:=zero_mul
alias sch:=subset_convexHull
alias ms:=map_smul
alias mz:=map_zero
alias ma:=map_add
alias mB:=map_sub
alias lA:=le_antisymm
alias mS:=map_sum
alias sfs:=Finsupp.support_finset_sum
alias ssn:=Finsupp.support_single_ne_zero
alias fsa2:=Finsupp.finset_sum_apply
alias lSg:=Finsupp.lsum_single
alias lHx:=Finsupp.lhom_ext'
alias sEs:=Finsupp.single_eq_same
alias nMs:=Finsupp.notMem_support_iff
alias iLn:=Finsupp.induction_linear
alias sSo:=Finsupp.smul_single_one
alias mRg:=Finset.mem_range
alias mSg:=Finset.mem_singleton
alias mIs:=Finset.mem_insert
alias sLs:=Finset.sum_le_sum
alias sCo:=Finset.sum_const
alias cUn:=Finset.card_univ
alias sSd:=Finset.sum_sub_distrib
alias sAd:=Finset.sum_add_distrib
alias aSe:=Finset.add_sum_erase
alias mKr:=LinearMap.mem_ker
alias lEr:=LinearMap.ext_ring
alias lRt:=LinearMap.range_eq_top
alias mOp:=Set.mem_ofPred_eq
alias mIn:=Set.mem_inter_iff
alias mUn:=Set.mem_union
alias mCp:=Set.mem_compl_iff
alias nAl:=norm_add_le
alias nSm:=norm_smul
alias rNn:=Real.norm_of_nonneg
alias mNn:=mul_nonneg
alias aSc:=add_sub_cancel_left
alias oPs:=Submodule.orthogonalProjection_mem_subspace_eq_self
alias mQa:=Submodule.mkQ_apply
alias lOn:=ContinuousLinearMap.le_opNorm
alias fZs:=Module.finrank_zero_of_subsingleton
alias iSa:=Function.iterate_succ_apply'
alias eEm:=Filter.eventuallyEq_of_mem
alias mCb:=Metric.mem_closedBall
alias mOi:=Metric.isOpen_iff
alias vMd:=AffineSubspace.vsub_mem_direction
alias vAm:=AffineSubspace.vadd_mem_of_mem_direction
lemma cc1 {X Y:Type*} [TS X] [TS Y] {p:Y->Prop} {f:X->Subtype p} (hf:Continuous f):Continuous (Subtype.val∘f):=csv.comp hf
lemma cs1 {X:Type*} [TS X] {p q:X->Prop} (h:∀x:Subtype p,q x.1):Continuous (fun x:Subtype p=>(⟨x.1,h x⟩:Subtype q)):=csv.subtype_mk h
lemma fsc0 {α β:Type*} [AddCommMonoid β] {s:Fs α} {f g:α->β} (hfg:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=fsc rfl hfg
structure QC where
 obj:ℕ->Type
 [addCommGroup:∀n,ACG (obj n)]
 [moduleQ:∀n,Module Q0 (obj n)]
 d:∀n,obj (n+1)→ₗ[Q0]obj n
 d_comp_d:∀n,(d n).comp (d (n+1))=0
instance (C:QC)(n:ℕ):ACG (C.obj n):=C.addCommGroup n
instance (C:QC)(n:ℕ):Module Q0 (C.obj n):=C.moduleQ n
namespace QC
variable (C D E:QC)
def cy (C:QC)(n:ℕ):Submodule Q0 (C.obj n) :=
 match n with
 | 0=>⊤
 | n+1=>ker (C.d n)
def bd (n:ℕ):Submodule Q0 (C.obj n) :=range (C.d n)
lemma bL (n:ℕ):C.bd n<=C.cy n:=by
 cases n with
 | zero=>exact le_top
 | succ n =>rintro _ ⟨x,rfl⟩;change C.d n (C.d (n+1) x)=0;exact lcf (C.d_comp_d n) x
def bS (n:ℕ):Submodule Q0 (C.cy n) :=(C.bd n).comap (C.cy n).subtype
abbrev H (n:ℕ):Type :=(C.cy n) ⧸ (C.bS n)
def kH (n:ℕ):C.cy n→ₗ[Q0]C.H n :=mkQ (C.bS n)
lemma kS (n:ℕ):Surjective (C.kH n) :=smq _
lemma kZ (n:ℕ)(z:C.cy n) :
  C.kH n z=0<->z.val∈C.bd n:=by
 rw[kH,mQa,qmk];rfl
lemma kE (n:ℕ)(b a:C.cy n) :
  C.kH n b=C.kH n a<->b.val-a.val∈C.bd n:=by
 rw[<-sub_eq_zero,<-mB,kZ];rfl
end QC
structure QM (C D:QC) where
 f:∀n,C.obj n→ₗ[Q0]D.obj n
 comm:∀n,(D.d n).comp (f (n+1))=(f n).comp (C.d n)
namespace QM
lemma ext {C D:QC}{a b:QM C D}(h:a.f=b.f):a=b:=by cases a;cases b;cases h;rfl
def id (C:QC):QM C C where
 f _:=lI
 comm _:=rfl
def comp {C D E:QC}(g:QM D E)(f:QM C D):QM C E where
 f n:=(g.f n).comp (f.f n)
 comm n:=by rw[<-comp_assoc,g.comm n,comp_assoc,f.comm n,<-comp_assoc]
lemma mC {C D:QC} (a:QM C D) {n:ℕ} {x:C.obj n}
  (b:x∈C.cy n):a.f n x∈D.cy n:=by
 cases n with
 | zero=>trivial
 | succ n =>change D.d n (a.f (n+1) x)=0;have h:=lcf (a.comm n) x;simp only[lca] at h;rw[h,b,mz]
lemma mD {C D:QC} (a:QM C D) {n:ℕ} {x:C.obj n}
  (b:x∈C.bd n):a.f n x∈D.bd n:=by
 rcases b with ⟨y,rfl⟩;refine⟨a.f (n+1) y,?_⟩;have h:=lcf (a.comm n) y;simpa only [lca] using h
def HM {C D:QC}(a:QM C D)(n:ℕ):C.H n→ₗ[Q0]D.H n :=mapQ (C.bS n) (D.bS n) ((a.f n).restrict fun _ b=>a.mC b) (fun _ b=>a.mD b)
@[simp]
lemma hM {C D:QC}(a:QM C D)(n:ℕ)(z:C.cy n) : a.HM n (C.kH n z)=D.kH n ⟨a.f n z.val,a.mC z.property⟩ :=
 rfl
@[simp]
lemma hi (C:QC)(n:ℕ):(QM.id C).HM n=lI:=by apply lEx;intro x;obtain⟨z,rfl⟩:=C.kS n x;rfl
@[simp]
lemma hc {C D E:QC}(a:QM D E)(b:QM C D)(n:ℕ) :
  (a.comp b).HM n=(a.HM n).comp (b.HM n):=by
 apply lEx;intro x;obtain⟨z,rfl⟩:=C.kS n x;rfl
end QM
structure QH {C D:QC} (φ ψ:QM C D) where
 h:∀n,C.obj n→ₗ[Q0]D.obj (n+1)
 comm_zero:∀x:C.obj 0,D.d 0 (h 0 x)=φ.f 0 x-ψ.f 0 x
 comm_succ:∀n (x:C.obj (n+1)),D.d (n+1) (h (n+1) x)+h n (C.d n x)=φ.f (n+1) x-ψ.f (n+1) x
lemma QH.hE {C D:QC} {b a:QM C D}
  (H:QH b a) (n:ℕ):b.HM n=a.HM n:=by
 apply lEx;intro x;obtain⟨z,rfl⟩:=C.kS n x;simp only[QM.hM,D.kE]
 cases n with
 | zero =>exact⟨H.h 0 z.val,H.comm_zero z.val⟩
 | succ n =>refine⟨H.h (n+1) z.val,?_⟩;have hz:C.d n z.val=0:=z.property;have c:=H.comm_succ n z.val;rw[hz,mz,az] at c;exact c
def QM.hQ {C D:QC}(d:QM C D)(c:QM D C)(b:QH (c.comp d) (QM.id C))(a:QH (d.comp c) (QM.id D))(n:ℕ):C.H n≃ₗ[Q0]D.H n :=LinearEquiv.ofLinear (d.HM n) (c.HM n) (by rw[<-QM.hc,a.hE n,QM.hi]) (by rw[<-QM.hc,b.hE n,QM.hi])
structure QE {A B C:QC}(i:QM A B)(p:QM B C):Prop where
 inj:∀n,Function.Injective (i.f n)
 surj:∀n,Surjective (p.f n)
 exact:∀n,range (i.f n)=ker (p.f n)
namespace QE
variable {A B C:QC} {i:QM A B} {p:QM B C}
lemma pI (h:QE i p)(n:ℕ)(a:A.obj n):p.f n (i.f n a)=0:=by have:i.f n a∈ker (p.f n):=(by rw[<-h.exact n];exact⟨a,rfl⟩);exact this
def dA (h:QE i p)(n:ℕ)(z:C.cy (n+1)):A.cy n:=by
 let b:B.obj (n+1):=cc (h.surj (n+1) z.val);have d:p.f (n+1) b=z.val:=ccs (h.surj (n+1) z.val);have c:B.d n b∈ker (p.f n):=(by change p.f n (B.d n b)=0;have hc:=lcf (p.comm n) b;simp only[lca] at hc;rw[<-hc,d];exact z.property);rw[<-h.exact n] at c;let a:A.obj n:=cc c;have e:i.f n a=B.d n b:=ccs c;refine⟨a,?_⟩
 cases n with
 | zero=>trivial
 | succ m =>change A.d m a=0;apply h.inj m;rw[mz];have hc:=lcf (i.comm m) a;simp only[lca] at hc;rw[<-hc,e];exact lcf (B.d_comp_d m) b
lemma dY (h:QE i p)(n:ℕ)(b:B.obj (n+1))(a:A.obj n)(c:i.f n a=B.d n b) :
  a∈A.cy n:=by
 cases n with
 | zero=>trivial
 | succ m =>change A.d m a=0;apply h.inj m;rw[mz];have hc:=lcf (i.comm m) a;simp only[lca] at hc;rw[<-hc,c];exact lcf (B.d_comp_d m) b
lemma dS (h:QE i p)(n:ℕ)(z:C.cy (n+1))(b:B.obj (n+1))(q:p.f (n+1) b=z.val)(a:A.obj n)(r:i.f n a=B.d n b)(g:a∈A.cy n) :
  A.kH n (h.dA n z)=A.kH n ⟨a,g⟩:=by
 rw[A.kE];dsimp only[dA];set d:=cc (h.surj (n+1) z.val);have f:p.f (n+1) d=z.val:=ccs (h.surj (n+1) z.val);have e:B.d n d∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n d)=0;have hc:=lcf (p.comm n) d;simp only[lca] at hc;rw[<-hc,f];exact z.property);set o:=cc e;have l:i.f n o=B.d n d:=ccs e;have c:d-b∈ker (p.f (n+1)):=(by change p.f (n+1) (d-b)=0;rw[mB,f,q,sS]);rw[<-h.exact (n+1)] at c;rcases c with ⟨j,k⟩;refine⟨j,?_⟩;apply h.inj n;have hc:=lcf (i.comm n) j;simp only[lca] at hc;rw[<-hc,k,mB,mB,l,r]
def delta (h:QE i p)(n:ℕ):C.H (n+1)→ₗ[Q0]A.H n :=liftQ (C.bS (n+1))
  { toFun:=fun z=>A.kH n (h.dA n z)
    map_add':=fun l k=>by
     obtain⟨d,f⟩:=h.surj (n+1) l.val;obtain⟨c,e⟩:=h.surj (n+1) k.val;have L:B.d n d∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n d)=0;have hc:=lcf (p.comm n) d;simp only[lca] at hc;rw[<-hc,f];exact l.property);have P:B.d n c∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n c)=0;have hc:=lcf (p.comm n) c;simp only[lca] at hc;rw[<-hc,e];exact k.property);rcases L with ⟨q,j⟩;rcases P with ⟨o,g⟩;have s:=h.dY n d q j;have u:=h.dY n c o g;have t:q+o∈A.cy n:=Submodule.add_mem _ s u;rw[h.dS n (l+k) (d+c) (by rw[ma,f,e];rfl) (q+o) (by rw[ma,j,g,ma]) t,h.dS n l d f q j s,h.dS n k c e o g u,<-ma];rfl
    map_smul':=fun r z=>by
     obtain⟨b,G⟩:=h.surj (n+1) z.val;have L:B.d n b∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n b)=0;have hc:=lcf (p.comm n) b;simp only[lca] at hc;rw[<-hc,G];exact z.property);rcases L with ⟨a,v⟩;have s:=h.dY n b a v;have hcr:r•a∈A.cy n:=Submodule.smul_mem _ r s;rw[RingHom.id_apply,h.dS n (r•z) (r•b) (by rw[ms,G];rfl) (r•a) (by rw[ms,v,ms]) hcr,h.dS n z b G a v s,<-ms];rfl }
  (by intro z hz;change A.kH n (h.dA n z)=0;rcases hz with ⟨Q,y⟩;obtain⟨w,F⟩:=h.surj (n+2) Q;have x:p.f (n+1) (B.d (n+1) w)=z.val:=(by have hc:=lcf (p.comm (n+1)) w;simp only[lca] at hc;rw[<-hc,F,y];rfl);have v:i.f n 0=B.d n (B.d (n+1) w):=(by rw[mz];exact (lcf (B.d_comp_d n) w).symm);rw[h.dS n z (B.d (n+1) w) x 0 v (Submodule.zero_mem _),A.kZ];exact Submodule.zero_mem _)
lemma dM (h:QE i p)(n:ℕ)(z:C.cy (n+1))(b:B.obj (n+1))(d:p.f (n+1) b=z.val)(a:A.obj n)(e:i.f n a=B.d n b)(c:a∈A.cy n) :
  h.delta n (C.kH (n+1) z)=A.kH n ⟨a,c⟩:=by
 exact h.dS n z b d a e c
lemma eB (h:QE i p)(n:ℕ) :
  range (i.HM n)=ker (p.HM n):=by
 ext x;obtain⟨z,rfl⟩:=B.kS n x;constructor
 . rintro⟨y,hy⟩;obtain⟨a,rfl⟩:=A.kS n y;rw[<-hy,QM.hM,mKr,QM.hM,C.kZ];change p.f n (i.f n a.val)∈C.bd n;rw[h.pI n a.val];exact Submodule.zero_mem _
 . intro j;rw[mKr,QM.hM,C.kZ] at j;rcases j with ⟨l,f⟩;obtain⟨d,g⟩:=h.surj (n+1) l;have c:z.val-B.d n d∈ker (p.f n):=(by change p.f n (z.val-B.d n d)=0;rw[mB];have hc:=lcf (p.comm n) d;simp only[lca] at hc;rw[<-hc,g,f,sS]);rw[<-h.exact n] at c;rcases c with ⟨a,k⟩
   have b:a∈A.cy n:=by
    cases n with
    | zero=>trivial
    | succ m =>change A.d m a=0;apply h.inj m;rw[mz];have hc:=lcf (i.comm m) a;simp only[lca] at hc;rw[<-hc,k,mB];have hz:B.d m z.val=0:=z.property;have e:B.d m (B.d (m+1) d)=0:=lcf (B.d_comp_d m) d;rw[hz,e,sS]
   refine⟨A.kH n ⟨a,b⟩,?_⟩;rw[QM.hM,B.kE];refine⟨-d,?_⟩;change B.d n (-d)=i.f n a-z.val;rw[map_neg,k];abel
lemma eC (h:QE i p)(n:ℕ) :
  range (p.HM (n+1))=ker (h.delta n):=by
 ext x;obtain⟨z,rfl⟩:=C.kS (n+1) x;constructor
 . rintro⟨y,hy⟩;obtain⟨b,rfl⟩:=B.kS (n+1) y;rw[<-hy,mKr,QM.hM];rw[h.dM n ⟨p.f (n+1) b.val,p.mC b.property⟩ b.val rfl 0 (by rw[mz];exact b.property.symm) (Submodule.zero_mem _)];exact mz _
 . intro j;rw[mKr] at j;obtain⟨b,k⟩:=h.surj (n+1) z.val;have f:B.d n b∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n b)=0;have hc:=lcf (p.comm n) b;simp only[lca] at hc;rw[<-hc,k];exact z.property);rcases f with ⟨a,l⟩
   have c:a∈A.cy n:=by
    cases n with
    | zero=>trivial
    | succ m =>change A.d m a=0;apply h.inj m;rw[mz];have hc:=lcf (i.comm m) a;simp only[lca] at hc;rw[<-hc,l];exact lcf (B.d_comp_d m) b
   rw[h.dM n z b k a l c,A.kZ] at j;rcases j with ⟨d,g⟩;have e:b-i.f (n+1) d∈B.cy (n+1):=(by change B.d n (b-i.f (n+1) d)=0;rw[mB];have hc:=lcf (i.comm n) d;simp only[lca] at hc;rw[hc,g,l,sS]);refine⟨B.kH (n+1) ⟨b-i.f (n+1) d,e⟩,?_⟩;rw[QM.hM,C.kE];change p.f (n+1) (b-i.f (n+1) d)-z.val∈C.bd (n+1);rw[mB,k,h.pI (n+1) d,sZ,sS];exact Submodule.zero_mem _
lemma eA (h:QE i p)(n:ℕ) :
  range (h.delta n)=ker (i.HM n):=by
 ext x;obtain⟨a,rfl⟩:=A.kS n x;constructor
 . rintro⟨y,hy⟩;obtain⟨z,rfl⟩:=C.kS (n+1) y;obtain⟨b,g⟩:=h.surj (n+1) z.val;have j:B.d n b∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n b)=0;have hc:=lcf (p.comm n) b;simp only[lca] at hc;rw[<-hc,g];exact z.property);rcases j with ⟨f,d⟩
   have c:f∈A.cy n:=by
    cases n with
    | zero=>trivial
    | succ m =>change A.d m f=0;apply h.inj m;rw[mz];have hc:=lcf (i.comm m) f;simp only[lca] at hc;rw[<-hc,d];exact lcf (B.d_comp_d m) b
   rw[h.dM n z b g f d c] at hy;rw[<-hy,mKr,QM.hM,B.kZ];exact⟨b,d.symm⟩
 . intro k;rw[mKr,QM.hM,B.kZ] at k;rcases k with ⟨b,g⟩;have e:p.f (n+1) b∈C.cy (n+1):=(by change C.d n (p.f (n+1) b)=0;have hc:=lcf (p.comm n) b;simp only[lca] at hc;rw[hc,g,h.pI n a.val]);refine⟨C.kH (n+1) ⟨p.f (n+1) b,e⟩,?_⟩;exact h.dM n ⟨p.f (n+1) b,e⟩ b rfl a.val g.symm a.property
lemma s0 (h:QE i p):Surjective (p.HM 0):=by intro x;obtain⟨z,rfl⟩:=C.kS 0 x;obtain⟨b,a⟩:=h.surj 0 z.val;refine⟨B.kH 0 ⟨b,trivial⟩,?_⟩;rw[QM.hM];congr 1;exact se a
lemma dN {A' B' C':QC}{s:QM A' B'}{r:QM B' C'}(h:QE i p)(v:QE s r)(l:QM A A')(d:QM B B')(k:QM C C')(y:d.comp i=s.comp l)(w:k.comp p=r.comp d)(n:ℕ) :
  (l.HM n).comp (h.delta n)=(v.delta n).comp (k.HM (n+1)):=by
 apply lEx;intro x;obtain⟨z,rfl⟩:=C.kS (n+1) x;obtain⟨b,t⟩:=h.surj (n+1) z.val;have o:B.d n b∈range (i.f n):=(by rw[h.exact n];change p.f n (B.d n b)=0;have hc:=lcf (p.comm n) b;simp only[lca] at hc;rw[<-hc,t];exact z.property);rcases o with ⟨a,u⟩
 have c:a∈A.cy n:=by
  cases n with
  | zero=>trivial
  | succ m =>change A.d m a=0;apply h.inj m;rw[mz];have hc:=lcf (i.comm m) a;simp only[lca] at hc;rw[<-hc,u];exact lcf (B.d_comp_d m) b
 simp only[lca,QM.hM];rw[h.dM n z b t a u c,QM.hM];have e:r.f (n+1) (d.f (n+1) b)=k.f (n+1) z.val:=(by have g:=ca (fun φ:QM B C'=>φ.f (n+1) b) w;simp only[QM.comp,lca] at g;rw[<-g,t]);have q:s.f n (l.f n a)=B'.d n (d.f (n+1) b):=(by have j:=ca (fun φ:QM A B'=>φ.f n a) y;simp only[QM.comp,lca] at j;have f:=lcf (d.comm n) b;simp only[lca] at f;rw[<-j,u,<-f]);symm;exact v.dM n ⟨k.f (n+1) z.val,k.mC z.property⟩ (d.f (n+1) b) e (l.f n a) q (l.mC c)
end QE
section LinearAlgHelpers
variable {V₁ V₂ V₃ V₄ V₅ W₁ W₂ W₃ W₄ W₅:Type*}
 [ACG V₁] [Module Q0 V₁] [ACG V₂] [Module Q0 V₂]
 [ACG V₃] [Module Q0 V₃] [ACG V₄] [Module Q0 V₄]
 [ACG V₅] [Module Q0 V₅]
 [ACG W₁] [Module Q0 W₁] [ACG W₂] [Module Q0 W₂]
 [ACG W₃] [Module Q0 W₃] [ACG W₄] [Module Q0 W₄]
 [ACG W₅] [Module Q0 W₅]
lemma a1 (k:V₁→ₗ[Q0]V₂)(j:V₂→ₗ[Q0]V₃)(e:V₃→ₗ[Q0]V₄)(i:V₄→ₗ[Q0]V₅)(P:W₁→ₗ[Q0]W₂)(h:W₂→ₗ[Q0]W₃)(b:W₃→ₗ[Q0]W₄)(s:W₄→ₗ[Q0]W₅)(L:V₁→ₗ[Q0]W₁)(a:V₂→ₗ[Q0]W₂)(d:V₃→ₗ[Q0]W₃)(g:V₄→ₗ[Q0]W₄)(r:V₅→ₗ[Q0]W₅)(h0:range k=ker j)(f2:range j=ker e)(f1:range e=ker i)(f0:range P=ker h)(c0:range h=ker b)(Z:range b=ker s)(i1:a.comp k=P.comp L)(i0:d.comp j=h.comp a)(h7:g.comp e=b.comp d)(h6:r.comp i=s.comp g)(W:Surjective L)(w:Bijective a)(v:Bijective g)(V:Function.Injective r) :
  Bijective d:=by
 have Y:∀x,a (k x)=P (L x):=fun x=>lcf i1 x;have z:∀x,d (j x)=h (a x):=fun x=>lcf i0 x;have y:∀x,g (e x)=b (d x):=fun x=>lcf h7 x;have X:∀x,r (i x)=s (g x):=fun x=>lcf h6 x;constructor
 . rw[injective_iff_map_eq_zero];intro x hx;have h4:g (e x)=0:=(by rw[y,hx,mz]);have h3:e x=0:=v.1 (by rw[h4,mz]);have p:x∈ker e:=h3;rw[<-f2] at p;rcases p with ⟨f,rfl⟩;have p1:h (a f)=0:=(by rw[<-z,hx]);have n:a f∈ker h:=p1;rw[<-f0] at n;rcases n with ⟨h2,R⟩;obtain⟨q,rfl⟩:=W h2;have p0:a (k q)=a f:=(by rw[Y,R]);have i2:k q=f:=w.1 p0;rw[<-i2];have:k q∈ker j:=(by rw[<-h0];exact⟨q,rfl⟩);exact this
 . intro o;obtain⟨F,u⟩:=v.2 (b o);have h5:r (i F)=0:=(by rw[X,u];have:b o∈ker s:=(by rw[<-Z];exact⟨o,rfl⟩);exact this);have p2:i F=0:=V (by rw[h5,mz]);have l:F∈ker i:=p2;rw[<-f1] at l;rcases l with ⟨G,T⟩;have t:b (o-d G)=0:=(by rw[mB,<-y,T,u,sS]);have c:o-d G∈ker b:=t;rw[<-c0] at c;rcases c with ⟨h1,Q⟩;obtain⟨f,U⟩:=w.2 h1;refine⟨G+j f,?_⟩;rw[ma,z,U,Q];abel
lemma a2 {U V W:Type*}[ACG U][Module Q0 U][ACG V][Module Q0 V][ACG W][Module Q0 W][FiniteDimensional Q0 V](f:U→ₗ[Q0]V)(g:V→ₗ[Q0]W)(h:range f=ker g) :
  finrank Q0 V=finrank Q0 (range f)+finrank Q0 (range g):=by
 have a:=LinearMap.finrank_range_add_finrank_ker g;rw[<-h] at a;omega
lemma a3 {U V W:Type*}[ACG U][Module Q0 U][ACG V][Module Q0 V][ACG W][Module Q0 W][FiniteDimensional Q0 U][FiniteDimensional Q0 W](f:U→ₗ[Q0]V)(g:V→ₗ[Q0]W)(h:range f=ker g) :
  FiniteDimensional Q0 V:=by
 have b:FiniteDimensional Q0 (ker g):=(by rw[<-h];exact inferInstance);have a:FiniteDimensional Q0 (V ⧸ ker g) :=LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange g).symm;exact Module.Finite.of_submodule_quotient (ker g)
lemma QE.ea {A B C:QC}{i:QM A B}{p:QM B C}(h:QE i p)(N:ℕ)(v:∀k≤ N,FiniteDimensional Q0 (A.H k))(u:∀k≤ N,FiniteDimensional Q0 (B.H k))(t:∀k≤ N,FiniteDimensional Q0 (C.H k))(f:SS (C.H (N+1))) : (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 (B.H k):ℤ)) =(∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 (A.H k):ℤ)) +
   (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 (C.H k):ℤ)):=by
 let r:ℕ->ℤ:=fun k=>(finrank Q0 (range (h.delta k)):ℤ)
 have b:∀k≤ N,(finrank Q0 (B.H k):ℤ) =(finrank Q0 (A.H k):ℤ)+(finrank Q0 (C.H k):ℤ)
    - r k-(if k=0 then 0 else r (k-1)):=by
  intro k q;have:=v k q;have:=u k q;have:=t k q;have g:=a2 (i.HM k) (p.HM k) (h.eB k)
  have j:finrank Q0 (A.H k) =finrank Q0 (range (i.HM k)) +
    finrank Q0 (range (h.delta k)):=by
   have o:=LinearMap.finrank_range_add_finrank_ker (i.HM k);rw[<-h.eA k] at o;omega
  cases k with
  | zero =>simp only[↓reduceIte,sZ];have c:finrank Q0 (range (p.HM 0))=finrank Q0 (C.H 0):=(by rw[lRt.mpr h.s0,finrank_top]);dsimp only[r];omega
  | succ m =>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
   have c:finrank Q0 (C.H (m+1)) =finrank Q0 (range (p.HM (m+1))) +
     finrank Q0 (range (h.delta m)):=by
    have o:=LinearMap.finrank_range_add_finrank_ker (h.delta m);rw[<-h.eC m] at o;omega
   dsimp only[r];omega
 have l:r N=0:=(by dsimp only[r];have:range (h.delta N)=⊥:=(by rw[Submodule.eq_bot_iff];rintro _ ⟨x,rfl⟩;rw[sse x 0,mz]);rw[this,finrank_bot];rfl)
 have d:∀M≤ N,(∑k∈frg (M+1),(-1:ℤ)^k*(finrank Q0 (B.H k):ℤ)) =(∑k∈frg (M+1),(-1:ℤ)^k*(finrank Q0 (A.H k):ℤ)) +(∑k∈frg (M+1),(-1:ℤ)^k*(finrank Q0 (C.H k):ℤ)) -
    (-1:ℤ)^M*r M:=by
  intro M hM
  induction M with
  | zero =>have w:=b 0 (Nat.zero_le N);simp only[↓reduceIte,sZ] at w;simp only[zA,Finset.range_one,Finset.sum_singleton,pow_zero,oM];omega
  | succ m s =>have e:=b (m+1) hM;simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at e;rw[sum_range_succ (n:=m+1),sum_range_succ (n:=m+1),sum_range_succ (n:=m+1),s (Nat.le_of_succ_le hM),e];ring
 have a:=d N le_rfl;rw[l,mZ,sZ] at a;exact a
end LinearAlgHelpers
abbrev Sd (p:ℕ):Type:=stdSimplex J (Fin (p+1))
def a4 {p:ℕ}(i:Fin (p+2)):C(Sd p,Sd (p+1)) :=⟨stdSimplex.map (SimplexCategory.δ i).toOrderHom,stdSimplex.continuous_map (SimplexCategory.δ i).toOrderHom⟩
lemma a5 {p:ℕ}(i:Fin (p+2))(t:Sd p)(j:Fin (p+2)) : (a4 i t).val j =
   ∑k:Fin (p+1) with i.succAbove k=j,t.val k:=by
 change (FunOnFinite.linearMap J J (SimplexCategory.δ i).toOrderHom t.val) j=_;rw[FunOnFinite.linearMap_apply_apply];rfl
lemma a6 {p:ℕ}(i:Fin (p+2))(t:Sd p)(k:Fin (p+1)) :
  (a4 i t).val (i.succAbove k)=t.val k:=by
 rw[a5,sum_eq_single k]
 . intro b _ c
   exfalso;exact c (i.succAbove_right_injective (by simp only[mfl,mu,true_and] at *;assumption))
 . intro a;exfalso;exact a (by simp)
lemma a7 {p:ℕ}(i:Fin (p+2))(t:Sd p) :
  (a4 i t).val i=0:=by
 rw[a5,sum_eq_zero];intro k a;simp only[mfl,mu,true_and] at a;exact absurd a (Fin.succAbove_ne i k)
lemma a8 {p:ℕ}(i:Fin (p+2))(j:Fin (p+2))(c:i<=j) :
  (a4 j.succ).comp (a4 i)=(a4 i.castSucc).comp (a4 j):=by
 ext t k;have b:=SimplexCategory.δ_comp_δ (n:=p) c
 have a:stdSimplex.map (S:=J) (SimplexCategory.δ i ≫ SimplexCategory.δ j.succ).toOrderHom =
   stdSimplex.map (S:=J) (SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc).toOrderHom:=by
  rw[b]
 have d:=congr_fun a t;simp only[ContinuousMap.comp_apply,a4,ContinuousMap.coe_mk];change (stdSimplex.map (S:=J) (SimplexCategory.δ j.succ).toOrderHom (stdSimplex.map (S:=J) (SimplexCategory.δ i).toOrderHom t)).val k =(stdSimplex.map (S:=J) (SimplexCategory.δ i.castSucc).toOrderHom (stdSimplex.map (S:=J) (SimplexCategory.δ j).toOrderHom t)).val k;rw[stdSimplex.map_comp_apply,stdSimplex.map_comp_apply];exact ca (fun y:Sd (p+2)=>y.val k) d
abbrev a9 (X:Type)[TS X](p:ℕ):Type :=C(Sd p,X) →₀ Q0
def b0 (X:Type)[TS X](p:ℕ) : a9 X (p+1)→ₗ[Q0]a9 X p :=lsum Q0 fun a =>lsr lI (∑i:Fin (p+2),(-1:Q0)^i.val•single (a.comp (a4 i)) (1:Q0))
@[simp]
lemma b1 (X:Type)[TS X](p:ℕ)(a:C(Sd (p+1),X)) : b0 X p (single a 1) =
   ∑i:Fin (p+2),(-1:Q0)^i.val•single (a.comp (a4 i)) (1:Q0):=by
 simp[b0]
lemma b2 (X:Type)[TS X](p:ℕ) :
  (b0 X p).comp (b0 X (p+1))=0:=by
 apply lHx;intro t;apply lEr;simp only[lca,lza,lsa,b1,mS,ms,smul_sum,smul_smul]
 have h:∀ (f:Fin (p+3)->Fin (p+2)->a9 X p),(∑i:Fin (p+3),∑j:Fin (p+2),f i j) =(∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.1.val<=k.2.val),f k.1 k.2) +(∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.2.val < k.1.val),
    f k.1 k.2):=by
  intro f;rw[<-Finset.sum_product',Finset.univ_product_univ,<-sum_filter_add_sum_filter_not (s:=(univ:Fs (Fin (p+3)×Fin (p+2)))) (p:=fun k=>k.1.val<=k.2.val)];congr 1;apply fsc
  . ext k;simp[not_le]
  . intros;rfl
 rw[h];let g:(k:Fin (p+3)×Fin (p+2))->k∈(univ:Fs _).filter (fun k=>k.1.val<=k.2.val)->Fin (p+3)×Fin (p+2):=fun k e =>(k.2.succ,k.1.castPred (by simp only[mfl,mu,true_and] at e;intro a;have y:k.1.val=p+2:=ca Fin.val a;omega))
 have r : (∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.1.val<=k.2.val),((-1:Q0)^k.1.val*(-1:Q0)^k.2.val) •single ((t.comp (a4 k.1)).comp (a4 k.2)) (1:Q0)) =-(∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.2.val < k.1.val),((-1:Q0)^k.1.val*(-1:Q0)^k.2.val) •
     single ((t.comp (a4 k.1)).comp (a4 k.2)) (1:Q0)):=by
  rw[<-sum_neg_distrib];refine sum_bij g ?_ ?_ ?_ ?_
  . intro k e;simp only[g,mfl,mu,true_and,val_succ,coe_castPred] at e ⊢;omega
  . intro n v l u o;simp only[g,Prod.mk.injEq] at o;have z:n.2=l.2:=Fin.succ_injective _ o.1;have F:n.1=l.1:=(by ext;have:=ca Fin.val o.2;simp only[coe_castPred] at this;exact this);exact Prod.ext F z
  . intro k e;simp only[mfl,mu,true_and] at e;have w:k.1≠0:=(by intro G;rw[G] at e;exact Nat.not_lt_zero _ e);refine⟨(k.2.castSucc,k.1.pred w),?_,?_⟩
    . simp only[mfl,mu,true_and,val_castSucc,Fin.val_pred];omega
    . ext
      . simp[g]
      . simp[g]
  . intro k e;simp only[mfl,mu,true_and] at e;have b:k.1≠Fin.last (p+2):=(by intro a;have y:=ca Fin.val a;simp at y;omega);let i:Fin (p+2):=k.1.castPred b;have c:i.castSucc=k.1:=Fin.castSucc_castPred k.1 b;have x:i<=k.2:=(by rw[le_iff_val_le_val];simpa[i] using e);have d:=a8 i k.2 x;rw[c] at d;change ((-1:Q0)^k.1.val*(-1:Q0)^k.2.val) •single (t.comp ((a4 k.1).comp (a4 k.2))) (1:Q0) =- (((-1:Q0)^k.2.succ.val*(-1:Q0)^i.val) •single (t.comp ((a4 k.2.succ).comp (a4 i))) (1:Q0));rw[d,<-neg_smul];congr 1;have q:i.val=k.1.val:=coe_castPred _ _;rw[q,val_succ,pow_succ];ring
 rw[r,neg_add_cancel]
abbrev SC (X:Type)[TS X]:QC where
 obj:=a9 X
 d:=b0 X
 d_comp_d:=b2 X
def SC.m {X Y:Type}[TS X][TS Y](f:C(X,Y)):QM (SC X) (SC Y) where
 f p:=lmapDomain Q0 Q0 (fun a:C(Sd p,X)=>f.comp a)
 comm p:=by apply lHx;intro a;apply lEr;simp only[lca,lsa,lmapDomain_apply,mapDomain_single,b1,mS,ms];rfl
@[simp]
lemma SC.ms0 {X Y:Type}[TS X][TS Y](f:C(X,Y))(p:ℕ)(a:C(Sd p,X))(q:Q0) :
  (SC.m f).f p (single a q)=single (f.comp a) q:=by
 simp[SC.m]
@[simp]
lemma SC.mi (X:Type)[TS X] :
  SC.m (cI X)=QM.id (SC X):=by
 apply QM.ext;funext p;apply lHx;intro a;apply lEr;change (SC.m (cI X)).f p (single a 1)=single a 1;rw[SC.ms0];rfl
lemma SC.mc {X Y Z:Type}[TS X][TS Y][TS Z](g:C(Y,Z))(f:C(X,Y)) :
  SC.m (g.comp f)=(SC.m g).comp (SC.m f):=by
 apply QM.ext;funext p;apply lHx;intro a;apply lEr;change (SC.m (g.comp f)).f p (single a 1) =(SC.m g).f p ((SC.m f).f p (single a 1));rw[SC.ms0,SC.ms0,SC.ms0];rfl
section BridgeToMathlib
open scoped Simplicial
def b3 (X:Type)[TS X](p:ℕ) : C(Sd p,X)≃(TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ where
 toFun σ:=ULift.up (TopCat.ofHom (σ.comp ⟨ULift.down,continuous_uliftDown⟩))
 invFun τ:=τ.down.hom.comp ⟨ULift.up,continuous_uliftUp⟩
 left_inv σ:=by ext t;rfl
 right_inv τ:=by
  cases τ with
  | up f=>rfl
def b4 (X:Type)[TS X](p:ℕ) : Cofan (fun (_:(TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)=>ModuleCat.of Q0 Q0) :=Cofan.mk (ModuleCat.of Q0 (a9 X p)) fun a =>ModuleCat.ofHom (Finsupp.lsingle ((b3 X p).symm a))
def b5 (X:Type)[TS X](p:ℕ) : IsColimit (b4 X p) :=Cofan.IsColimit.mk _ (fun s=>ModuleCat.ofHom (lsum Q0 fun a=>(s.inj (b3 X p a)).hom)) (fun s c=>by
   ext1;apply lEr;simp[b4])
  (fun s m hm=>by
   ext1;apply lHx;intro a;apply lEr;have h:=hm (b3 X p a);have b:=ca (fun f:ModuleCat.of Q0 Q0 ⟶ s.pt=>f.hom (1:Q0)) h;change m.hom (single a 1)=(s.inj (b3 X p a)).hom 1 at b;change m.hom (single a 1) =(lsum Q0 fun a=>(s.inj (b3 X p a)).hom) (single a 1);rw[b,lSg])
def b6 (X:Type)[TS X](p:ℕ) : ModuleCat.of Q0 (a9 X p) ≅ (((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).obj (TopCat.of X)).X p :=(b5 X p).coconePointUniqueUpToIso ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan (ModuleCat.of Q0 Q0) p)
lemma b7 (X:Type)[TS X](p:ℕ)(a:C(Sd p,X)) : (b6 X p).hom.hom (single a (1:Q0)) =((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R:=ModuleCat.of Q0 Q0)
    (b3 X p a)).hom 1:=by
 have h:=(b5 X p).comp_coconePointUniqueUpToIso_hom ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan (ModuleCat.of Q0 Q0) p) ⟨b3 X p a⟩;exact ca (fun f:ModuleCat.of Q0 Q0 ⟶ _=>f.hom (1:Q0)) h
lemma b8 (X:Type)[TS X](p:ℕ) : ModuleCat.ofHom (b0 X p) ≫ (b6 X p).hom =(b6 X (p+1)).hom ≫ (((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).obj
     (TopCat.of X)).d (p+1) p:=by
 ext1;apply lHx;intro d;apply lEr;simp only[ModuleCat.hom_comp,lca,ModuleCat.hom_ofHom,lsa,b1,mS,ms];rw[b7];have e:=(TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R:=ModuleCat.of Q0 Q0) (b3 X (p+1) d);have c:=ca (fun f:ModuleCat.of Q0 Q0 ⟶ _=>f.hom (1:Q0)) e;simp only[ModuleCat.hom_comp,lca,ModuleCat.hom_sum,ModuleCat.hom_smul,LinearMap.sum_apply,LinearMap.smul_apply] at c;have b:((((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).obj (TopCat.of X)).d (p+1) p).hom (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R:=ModuleCat.of Q0 Q0) (b3 X (p+1) d)).hom 1) =∑i:Fin (p+2),(-1:ℤ)^i.val •((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R:=ModuleCat.of Q0 Q0) ((TopCat.toSSet.obj (TopCat.of X)).δ i (b3 X (p+1) d))).hom 1:=c;rw[b];apply fsc0;intro i _;rw[b7];have a:(TopCat.toSSet.obj (TopCat.of X)).δ i (b3 X (p+1) d) =b3 X p (d.comp (a4 i)):=rfl;rw[a,<-Int.cast_smul_eq_zsmul Q0 ((-1:ℤ)^i.val)];congr 1;simp
lemma b9 {X Y:Type}[TS X][TS Y](f:C(X,Y))(p:ℕ) : ModuleCat.ofHom ((SC.m f).f p) ≫ (b6 Y p).hom =(b6 X p).hom ≫ ((((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).map
     (TopCat.ofHom f)).f p):=by
 ext1;apply lHx;intro c;apply lEr;simp only[ModuleCat.hom_comp,lca,ModuleCat.hom_ofHom,lsa];rw[SC.ms0,b7,b7];have d:=SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of Q0 Q0) (b3 X p c);have b:=ca (fun g:ModuleCat.of Q0 Q0 ⟶ _=>g.hom (1:Q0)) d;simp only[ModuleCat.hom_comp,lca] at b;have a:(((((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).map (TopCat.ofHom f)).f p)).hom (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R:=ModuleCat.of Q0 Q0) (b3 X p c)).hom 1) =((TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R:=ModuleCat.of Q0 Q0) ((TopCat.toSSet.map (TopCat.ofHom f)).app _ (b3 X p c))).hom 1:=b;rw[a];rfl
abbrev QC.tC (C:QC):ChainComplex (ModuleCat Q0) ℕ :=ChainComplex.of (fun n=>ModuleCat.of Q0 (C.obj n)) (fun n=>ModuleCat.ofHom (C.d n)) (fun n=>by ext x;exact lcf (C.d_comp_d n) x)
@[simp]
lemma QC.tD (C:QC)(n:ℕ):C.tC.d (n+1) n=ModuleCat.ofHom (C.d n):=by dsimp only[QC.tC,ChainComplex.of];exact ChainComplex.of_d _ _ n
def c1 {M N:ModuleCat Q0}(e:M ≅ N):(M:Type)≃ₗ[Q0](N:Type) :=LinearEquiv.ofLinear e.hom.hom e.inv.hom (by
   ext x;have h:=ca (fun f:N ⟶ N=>f.hom x) e.inv_hom_id;simpa using h)
  (by ext x;have h:=ca (fun f:M ⟶ M=>f.hom x) e.hom_inv_id;simpa using h)
def c2 (X:Type)[TS X] : (SC X).tC ≅ ((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).obj (TopCat.of X) :=HomologicalComplex.Hom.isoOfComponents (b6 X) (by intro i j a;dsimp[down] at a;subst a;rw[QC.tD];exact (b8 X j).symm)
def QC.ht (C:QC)(n:ℕ) :
  C.H n≃ₗ[Q0](C.tC.homology n:Type):=by
 let S:=C.tC.sc n;have k:S.homology ≅ S.moduleCatLeftHomologyData.H:=S.moduleCatHomologyIso
 have i:ker S.g.hom=C.cy n:=by
  cases n with
  | zero =>have f:¬ ∃j:ℕ,(down ℕ).Rel 0 j:=(by rintro⟨j,hj⟩;change j+1=0 at hj;omega);have a:(down ℕ).next 0=0 :=ComplexShape.next_eq_self (down ℕ) 0 (fun h=>f ⟨_,h⟩);have p:S.g.hom=0:=(by change (C.tC.d 0 ((down ℕ).next 0)).hom=0;rw[a,C.tC.shape 0 0 (by change ¬ (0+1=0);omega)];rfl);rw[p,ker_zero];rfl
  | succ m =>have a:(down ℕ).next (m+1)=m:=ComplexShape.next_eq' _ (by rfl);ext x;simp only[mKr];change (C.tC.d (m+1) ((down ℕ).next (m+1))).hom x=0<->C.d m x=0;rw[a,C.tD m];rfl
 have c:range S.f.hom=C.bd n:=(by have d:(down ℕ).prev n=n+1:=ComplexShape.prev_eq' _ (by rfl);ext y;simp only[LinearMap.mem_range,QC.bd];change (∃x,(C.tC.d ((down ℕ).prev n) n).hom x=y)<->∃x,C.d n x=y;rw[d,C.tD n];rfl);let Q:Submodule Q0 (ker S.g.hom):=range S.moduleCatToCycles
 let l:C.cy n≃ₗ[Q0]ker S.g.hom :=
  LinearEquiv.ofEq (C.cy n) (ker S.g.hom) i.symm
 have b:∀z:ker S.g.hom,z∈Q<->z.val∈C.bd n:=by
  intro z;rw[<-c];constructor
  . rintro⟨x,hx⟩;exact⟨x,ca val hx⟩
  . rintro⟨x,hx⟩;exact⟨x,se hx⟩
 let o:C.H n→ₗ[Q0](ker S.g.hom ⧸ Q) :=
  liftQ (C.bS n) ((mkQ Q).comp l.toLinearMap) (by intro z hz;rw[mKr,lca,mQa,qmk,b];exact hz)
 let g:(ker S.g.hom ⧸ Q)→ₗ[Q0]C.H n :=
  liftQ Q ((mkQ (C.bS n)).comp l.symm.toLinearMap) (by intro z hz;rw[mKr,lca,mQa,qmk];exact (b z).mp hz)
 let e:C.H n≃ₗ[Q0](S.moduleCatLeftHomologyData.H:Type) :=
  LinearEquiv.ofLinear o g (by
    apply lEx;intro q;obtain⟨z,rfl⟩:=smq Q q;rfl)
   (by apply lEx;intro q;obtain⟨z,rfl⟩:=smq (C.bS n) q;rfl)
 exact e.trans (c1 k.symm)
def QM.tC {C D:QC}(a:QM C D) : C.tC ⟶ D.tC where
 f n:=ModuleCat.ofHom (a.f n)
 comm' i j hij:=by dsimp[down] at hij;subst hij;rw[QC.tD,QC.tD];ext x;exact lcf (a.comm j) x
lemma QC.hn {C D:QC}(f:QM C D)(n:ℕ)(x:C.H n) : D.ht n (f.HM n x) =
   (HomologicalComplex.homologyMap f.tC n).hom (C.ht n x):=by
 obtain⟨z,rfl⟩:=C.kS n x
 let fsc:C.tC.sc n ⟶ D.tC.sc n :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat Q0) (down ℕ) n).map f.tC
 have o:z.val∈ker (C.tC.sc n).g.hom:=by
  cases n with
  | zero =>have c:¬ ∃j:ℕ,(down ℕ).Rel 0 j:=(by rintro⟨j,hj⟩;change j+1=0 at hj;omega);have a:(down ℕ).next 0=0 :=ComplexShape.next_eq_self (down ℕ) 0 (fun h=>c ⟨_,h⟩);change ((C.tC.d 0 ((down ℕ).next 0)).hom) z.val=0;rw[a,C.tC.shape 0 0 (by change ¬ (0+1=0);omega)];rfl
  | succ m =>have a:(down ℕ).next (m+1)=m:=ComplexShape.next_eq' _ rfl;change ((C.tC.d (m+1) ((down ℕ).next (m+1))).hom) z.val=0;rw[a,C.tD m];exact z.property
 have l:f.f n z.val∈ker (D.tC.sc n).g.hom:=by
  cases n with
  | zero =>have c:¬ ∃j:ℕ,(down ℕ).Rel 0 j:=(by rintro⟨j,hj⟩;change j+1=0 at hj;omega);have a:(down ℕ).next 0=0 :=ComplexShape.next_eq_self (down ℕ) 0 (fun h=>c ⟨_,h⟩);change ((D.tC.d 0 ((down ℕ).next 0)).hom) (f.f 0 z.val)=0;rw[a,D.tC.shape 0 0 (by change ¬ (0+1=0);omega)];rfl
  | succ m =>have a:(down ℕ).next (m+1)=m:=ComplexShape.next_eq' _ rfl;change ((D.tC.d (m+1) ((down ℕ).next (m+1))).hom) (f.f (m+1) z.val)=0;rw[a,D.tD m];exact f.mC z.property
 let p:(C.tC.sc n).moduleCatLeftHomologyData.K:=⟨z.val,o⟩;let s:(D.tC.sc n).moduleCatLeftHomologyData.K:=⟨f.f n z.val,l⟩;have k:=ca (fun g:(C.tC.sc n).moduleCatLeftHomologyData.K ⟶ _=>g.hom p) (C.tC.sc n).moduleCatCyclesIso_inv_π;have i:=ca (fun g:(D.tC.sc n).moduleCatLeftHomologyData.K ⟶ _=>g.hom s) (D.tC.sc n).moduleCatCyclesIso_inv_π
 have d:(C.tC.sc n).homologyπ ≫ ShortComplex.homologyMap fsc =
   ShortComplex.cyclesMap fsc ≫ (D.tC.sc n).homologyπ:=by
  simp
 have e:((C.tC.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap fsc).hom p =
   ((D.tC.sc n).moduleCatCyclesIso.inv).hom s:=by
  apply (ModuleCat.mono_iff_injective (D.tC.sc n).iCycles).mp inferInstance;have v:=ca (fun g=>g.hom p) (by simp : (C.tC.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap fsc ≫ (D.tC.sc n).iCycles =(C.tC.sc n).moduleCatCyclesIso.inv ≫ (C.tC.sc n).iCycles ≫ fsc.τ₂);have u:=ca (fun g=>g.hom p) (C.tC.sc n).moduleCatCyclesIso_inv_iCycles;have t:=ca (fun g=>g.hom s) (D.tC.sc n).moduleCatCyclesIso_inv_iCycles;simp only[ModuleCat.hom_comp,lca] at v u t;change ((D.tC.sc n).iCycles.hom) (((ShortComplex.cyclesMap fsc).hom) (((C.tC.sc n).moduleCatCyclesIso.inv.hom) p)) =((D.tC.sc n).iCycles.hom) (((D.tC.sc n).moduleCatCyclesIso.inv.hom) s);rw[v,u,t];rfl
 have r:D.ht n (f.HM n (C.kH n z)) =((D.tC.sc n).moduleCatHomologyIso.inv.hom)
    ((D.tC.sc n).moduleCatLeftHomologyData.π.hom s):=by
  dsimp only[QC.ht,c1];rfl
 have q:C.ht n (C.kH n z) =((C.tC.sc n).moduleCatHomologyIso.inv.hom)
    ((C.tC.sc n).moduleCatLeftHomologyData.π.hom p):=by
  dsimp only[QC.ht,c1];rfl
 rw[r,q];simp only[ModuleCat.hom_comp,lca] at k i;rw[<-i,<-k]
 have b:=ca (fun g=>g.hom (((C.tC.sc n).moduleCatCyclesIso.inv).hom p))
  d
 simp only[ModuleCat.hom_comp,lca] at b;change _=(ShortComplex.homologyMap fsc).hom _;rw[b];exact ca ((D.tC.sc n).homologyπ.hom) e.symm
def SC.hs (X:Type)[TS X](i:ℕ) : (SC X).H i ≃ₗ[Q0] (((singularHomologyFunctor (ModuleCat Q0) i).obj (ModuleCat.of Q0 Q0)).obj (TopCat.of X):Type) :=((SC X).ht i).trans (c1 ((HomologicalComplex.homologyFunctor _ _ i).mapIso (c2 X)))
lemma SC.hH {X Y:Type}[TS X][TS Y]{f g:C(X,Y)}(H:Ht0 f g)(i:ℕ) :
  (SC.m f).HM i=(SC.m g).HM i:=by
 have c:TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g):=H;have a:=c.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Q0 Q0) i
 have b:∀ (h:C(X,Y)),(SC.m h).tC ≫ (c2 Y).hom =(c2 X).hom ≫
     ((singularChainComplexFunctor (ModuleCat Q0)).obj (ModuleCat.of Q0 Q0)).map (TopCat.ofHom h):=by
  intro h;apply HomologicalComplex.hom_ext;intro p;exact b9 h p
 have d:HomologicalComplex.homologyMap (SC.m f).tC i =
   HomologicalComplex.homologyMap (SC.m g).tC i:=by
  have k:=ca (fun e=>HomologicalComplex.homologyMap e i) (b f);have j:=ca (fun e=>HomologicalComplex.homologyMap e i) (b g);simp only[HomologicalComplex.homologyMap_comp] at k j;rw[<-cancel_mono (HomologicalComplex.homologyMap (c2 Y).hom i),k,j,a]
 apply lEx;intro x;apply ((SC Y).ht i).injective;rw[QC.hn,QC.hn,d]
def SC.he {X Y:Type}[TS X][TS Y](e:Hq0 X Y)(i:ℕ):(SC X).H i≃ₗ[Q0](SC Y).H i :=LinearEquiv.ofLinear ((SC.m e.toFun).HM i) ((SC.m e.invFun).HM i) (by
   rw[<-QM.hc,<-SC.mc,SC.hH e.right_inv.some i,SC.mi,QM.hi])
  (by rw[<-QM.hc,<-SC.mc,SC.hH e.left_inv.some i,SC.mi,QM.hi])
def SC.hz:(SC PUnit.{1}).H 0≃ₗ[Q0]Q0:=by
 let a:C(Sd 0,PUnit.{1}):=cmC _ PUnit.unit;have b:∀p (e:C(Sd p,PUnit.{1})),e=cmC _ PUnit.unit:=(by intro p e;ext t);have f:b0 PUnit.{1} 0=0:=(by apply lHx;intro e;apply lEr;simp only[lca,lza,lsa,b1];rw[Fin.sum_univ_two];simp only[val_zero,pow_zero,os,Fin.val_one,pow_one,neg_smul];rw[b 0 (e.comp (a4 0)),b 0 (e.comp (a4 1)),add_neg_cancel]);have g:(SC PUnit.{1}).bd 0=⊥:=(by change range (b0 PUnit.{1} 0)=⊥;rw[f,range_zero])
 refine LinearEquiv.ofLinear (liftQ ((SC PUnit.{1}).bS 0)
   { toFun:=fun z=>(z.val:a9 PUnit.{1} 0) a
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
   (by intro z hz;change z.val∈(SC PUnit.{1}).bd 0 at hz;rw[g,Submodule.mem_bot] at hz;change (z.val:a9 PUnit.{1} 0) a=0;rw[hz];rfl))
  { toFun:=fun q=>(SC PUnit.{1}).kH 0 ⟨single a q,trivial⟩
    map_add':=fun d c=>by
     rw[<-ma];congr 1;apply se;exact Finsupp.single_add a d c
    map_smul':=fun r q=>by
     rw[<-ms];congr 1;apply se;exact (smul_single r a q).symm }
  (by apply lEx;intro q;change (single a q) a=q;simp)
  (by apply lEx;intro x;obtain⟨z,rfl⟩:=(SC PUnit.{1}).kS 0 x;change (SC PUnit.{1}).kH 0 ⟨single a (z.val a),trivial⟩ =(SC PUnit.{1}).kH 0 z;apply ca ((SC PUnit.{1}).kH 0);apply se;ext τ;rw[b 0 τ];simp[a])
lemma SC.hu (n:ℕ):SS ((SC PUnit.{1}).H (n+1)):=by
 have h:∀p (o:C(Sd p,PUnit.{1})),o=cmC _ PUnit.unit:=(by intro p o;ext t);let c:∀p,C(Sd p,PUnit.{1}):=fun p=>cmC _ PUnit.unit
 have d:∀p,b0 PUnit.{1} p (single (c (p+1)) 1) =
   (∑i:Fin (p+2),(-1:Q0)^i.val)•single (c p) 1:=by
  intro p;rw[b1,sum_smul];apply fsc0;intro i _;rw[h p ((c (p+1)).comp (a4 i))]
 have a:∀k:ℕ,(∑i:Fin (2*k+1),(-1:Q0)^i.val)=1:=by
  intro k
  induction k with
  | zero=>simp
  | succ k q =>
   have s:(∑i:Fin (2*(k+1)+1),(-1:Q0)^i.val) =(∑i:Fin (2*k+1),(-1:Q0)^i.val) +
     (-1:Q0)^(2*k+1)+(-1:Q0)^(2*k+2):=by
    rw[show 2*(k+1)+1=(2*k+1+1)+1 by omega,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc];simp[val_castSucc]
   rw[s,q];simp[pow_add,pow_mul]
 refine⟨fun x y=>?_⟩;obtain⟨x,rfl⟩:=(SC PUnit.{1}).kS (n+1) x;obtain⟨y,rfl⟩:=(SC PUnit.{1}).kS (n+1) y;rw[(SC PUnit.{1}).kE];have b:∀p (z:a9 PUnit.{1} p),z=single (c p) (z (c p)):=(by intro p z;ext τ;rw[h p τ];simp[c]);rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
 . refine⟨single (c (k+k+2)) (((x.val-y.val:a9 PUnit.{1} (k+k+1))) (c (k+k+1))),?_⟩;change b0 PUnit.{1} (k+k+1) _=_;rw[<-sSo,ms,d (k+k+1)];have hs:(∑i:Fin (k+k+1+2),(-1:Q0)^i.val)=1:=(by have j:k+k+1+2=2*(k+1)+1:=(by omega);rw[j];exact a (k+1));rw[hs,os,sSo];exact (b (k+k+1) (x.val-y.val)).symm
 . have e:∀z:(SC PUnit.{1}).cy (2*k+1+1),z.val=0:=(by intro z;have l:b0 PUnit.{1} (2*k+1) z.val=0:=z.property;have g:=b (2*k+2) z.val;rw[g,<-sSo,ms,d (2*k+1)] at l;have hs:(∑i:Fin (2*k+1+2),(-1:Q0)^i.val)=1:=(by have j:2*k+1+2=2*(k+1)+1:=(by omega);rw[j];exact a (k+1));rw[hs,os,sSo] at l;have r:(z.val:a9 PUnit.{1} (2*k+2)) (c (2*k+2))=0:=(by have:=ca (fun f:a9 PUnit.{1} (2*k+1)=>f (c (2*k+1))) l;simpa using this);rw[g,r,Finsupp.single_zero]);rw[e x,e y,sS];exact Submodule.zero_mem _
lemma SC.hm {X:Type}[TS X][IsEmpty X](n:ℕ) :
  SS ((SC X).H n):=by
 have c:IsEmpty (C(Sd n,X)) :=⟨fun d=>IsEmpty.false (d (Classical.arbitrary (Sd n)))⟩;have:SS (a9 X n):=uniqueOfLeft.instSubsingleton
 exact⟨fun a b=>by
  obtain⟨a,rfl⟩:=(SC X).kS n a;obtain⟨b,rfl⟩:=(SC X).kS n b;congr 1;apply se;exact sse _ _⟩
def SC.hp {X:Type}[TS X]{L:Type}[Fintype L](U:L->Set X)(y:∀i,iO (U i))(o:Pairwise fun i j=>Disjoint (U i) (U j))(P:∀x:X,∃i,x∈U i)(n:ℕ) :
  (SC X).H n≃ₗ[Q0]((i:L)->(SC (U i)).H n):=by
 have F:∀p (e:C(Sd p,X)),∃! i:L,sRg e⊆U i:=by
  intro p e;have V:IsConnected (sRg e):=isConnected_range e.continuous;obtain⟨d⟩:=(inferInstance:Ne0 (Sd p));obtain⟨i,hi⟩:=P (e d);refine⟨i,?_,?_⟩
  . have f1:IsClosed (U i):=by
     rw[<-isOpen_compl_iff]
     have W:(U i)ᶜ=⋃j≠i,U j:=by
      ext x;simp only[mCp,miU];constructor
      . intro hx;obtain⟨j,v⟩:=P x;exact⟨j,fun r=>hx (r ▸ v),v⟩
      . rintro⟨j,r,v⟩ hxi;exact Set.disjoint_left.mp (o r) v hxi
     rw[W];exact isOpen_biUnion fun j _=>y j
    exact V.isPreconnected.subset_left_of_subset_union (y i) f1.isOpen_compl
     disjoint_compl_right (by simp) ⟨e d,⟨d,rfl⟩,hi⟩
  . intro j v
    by_contra r
    exact Set.disjoint_left.mp (o r) (v ⟨d,rfl⟩) hi
 let g:∀i,QM (SC (U i)) (SC X):=fun i =>SC.m ⟨val,csv⟩
 let l:∀ (i:L) (p:ℕ),a9 X p→ₗ[Q0]a9 (U i) p:=fun i p =>
  lsum Q0 fun e =>
   if h:sRg e⊆U i then
    lsr lI (single ⟨fun t=>⟨e t,h ⟨t,rfl⟩⟩,e.continuous.subtype_mk _⟩ (1:Q0))
   else 0
 have c:∀i p (e:C(Sd p,X)) (q:Q0),l i p (single e q) =if h:sRg e⊆U i then
     single ⟨fun t=>⟨e t,h ⟨t,rfl⟩⟩,e.continuous.subtype_mk _⟩ q
    else 0:=by
  intro i p e q;dsimp only[l];rw[lSg]
  split_ifs with h
  . simp[smul_single]
  . rfl
 let k:∀i,QM (SC X) (SC (U i)):=fun i =>
  { f:=l i
    comm:=fun p=>by
     apply lHx;intro e;apply lEr;simp only[lca,lsa,b1,mS,ms,c]
     by_cases h:sRg e⊆U i
     . simp only[dif_pos h,b1];apply fsc0;intro j _;have v:sRg (e.comp (a4 j))⊆U i:=(by rintro _ ⟨t,rfl⟩;exact h ⟨a4 j t,rfl⟩);simp only[dif_pos v];rfl
     . simp only[dif_neg h,mz];symm;apply sum_eq_zero;intro j _;have v:¬ sRg (e.comp (a4 j))⊆U i:=(by intro s;obtain⟨i',c0,_⟩:=F (p+1) e;have f0:i'≠i:=fun W=>h (W ▸ c0);obtain⟨d⟩:=(inferInstance:Ne0 (Sd p));exact Set.disjoint_left.mp (o f0) (c0 ⟨a4 j d,rfl⟩) (s ⟨d,rfl⟩));simp only[dif_neg v,smul_zero] }
 have Z:∀i j p (x:a9 (U j) p),
   (k i).f p ((g j).f p x)=if h:i=j then h ▸ x else 0:=by
  intro i j p x
  induction x using iLn with
  | zero =>
   change (k i).f p ((g j).f p 0)=_;rw[mz,mz]
   split_ifs with u
   . subst u;rfl
   . rfl
  | add a b ha hb =>
   change (k i).f p ((g j).f p (a+b))=_;rw[ma,ma,ha,hb]
   split_ifs with u
   . subst u;rfl
   . simp
  | single e q =>
   change l i p ((SC.m ⟨val,csv⟩).f p (single e q))=_;rw[SC.ms0,c]
   by_cases u:i=j
   . subst u;have s:sRg ((⟨val,csv⟩:C(U i,X)).comp e)⊆U i:=(by rintro _ ⟨t,rfl⟩;exact (e t).property);simp only[dif_pos s,↓reduceDIte];rfl
   . have s:¬ sRg ((⟨val,csv⟩:C(U j,X)).comp e)⊆U i:=(by intro hs;obtain⟨d⟩:=(inferInstance:Ne0 (Sd p));exact Set.disjoint_left.mp (o u) (hs ⟨d,rfl⟩) (e d).property);rw[dif_neg s,dif_neg u]
 have w:∀p (x:a9 X p),
   ∑i:L,(g i).f p ((k i).f p x)=x:=by
  intro p x
  induction x using iLn with
  | zero =>change ∑i:L,(g i).f p ((k i).f p 0)=0;simp only[mz,sum_const_zero]
  | add a b ha hb =>change ∑i:L,(g i).f p ((k i).f p (a+b))=a+b;simp_rw[ma,sAd];rw[ha,hb]
  | single e q =>
   obtain⟨G,T,Q⟩:=F p e;rw[sum_eq_single G]
   . change (SC.m ⟨val,csv⟩).f p (l G p (single e q))=_;rw[c,dif_pos T,SC.ms0];rfl
   . intro j _ r;have Y:¬ sRg e⊆U j:=fun v=>r (Q j v);change (g j).f p (l j p (single e q))=0;rw[c,dif_neg Y,mz]
   . intro hi;exact absurd (mu G) hi
 refine LinearEquiv.ofLinear (LinearMap.pi fun i=>(k i).HM n) (∑i:L,((g i).HM n).comp (LinearMap.proj i))
  ?_ ?_
 . apply lEx;intro f;funext i;simp only[lca,pi_apply,LinearMap.sum_apply,proj_apply,lia,mS];rw[sum_eq_single i]
   . obtain⟨z,hz⟩:=(SC (U i)).kS n (f i);rw[<-hz,QM.hM,QM.hM];congr 1;apply se;simpa using Z i i n z.val
   . intro j _ r;obtain⟨z,hz⟩:=(SC (U j)).kS n (f j);rw[<-hz,QM.hM,QM.hM,(SC (U i)).kZ];change (k i).f n ((g j).f n z.val)∈(SC (U i)).bd n;have h0:=Z i j n z.val;rw[dif_neg r.symm] at h0;rw[h0];exact Submodule.zero_mem _
   . intro hi;exact absurd (mu i) hi
 . apply lEx;intro x;obtain⟨z,rfl⟩:=(SC X).kS n x;simp only[lca,LinearMap.sum_apply,proj_apply,pi_apply,lia];have R:∀i:L,((g i).HM n) (((k i).HM n) ((SC X).kH n z)) =(SC X).kH n ⟨(g i).f n ((k i).f n z.val),(g i).mC ((k i).mC z.property)⟩:=fun _=>rfl;simp_rw[R];rw[<-mS];apply ca ((SC X).kH n);apply se;rw[AddSubmonoidClass.coe_finset_sum];exact w n z.val
end BridgeToMathlib
section AffineChains
variable {E:Type} [NormedAddCommGroup E] [NormedSpace J E]
abbrev c3 (E:Type)(p:ℕ):Type:=(Fin (p+1)->E) →₀ Q0
def c4 {p:ℕ}(v:Fin (p+1)->E):C(Sd p,E) where
 toFun t:=∑j:Fin (p+1),t.val j•v j
 continuous_toFun:=continuous_finset_sum univ fun j _ =>((continuous_apply j).comp csv).smul cc0
lemma c5 {p:ℕ}(v:Fin (p+2)->E)(i:Fin (p+2)) :
  (c4 v).comp (a4 i)=c4 (v∘i.succAbove):=by
 ext t;simp only[ContinuousMap.comp_apply,c4,ContinuousMap.coe_mk];rw[Fin.sum_univ_succAbove _ i,a7,zs,zA];apply fsc0;intro k _;rw[a6];rfl
def c6 (E:Type)(p:ℕ):c3 E (p+1)→ₗ[Q0]c3 E p :=lsum Q0 fun v =>lsr lI (∑i:Fin (p+2),(-1:Q0)^i.val•single (v∘i.succAbove) (1:Q0))
@[simp]
lemma c7 (E:Type)(p:ℕ)(v:Fin (p+2)->E) : c6 E p (single v 1) =
   ∑i:Fin (p+2),(-1:Q0)^i.val•single (v∘i.succAbove) (1:Q0):=by
 simp[c6]
def c8 (E:Type):c3 E 0→ₗ[Q0]Q0 :=lsum Q0 fun _=>lI
@[simp]
lemma c9 (E:Type)(v:Fin 1->E)(q:Q0) :
  c8 E (single v q)=q:=by
 simp[c8]
lemma d0 (E:Type):(c8 E).comp (c6 E 0)=0:=by apply lHx;intro v;apply lEr;simp only[lca,lza,lsa,c7,mS,ms,c9];rw[Fin.sum_univ_two];simp
lemma d1 (E:Type)(p:ℕ):(c6 E p).comp (c6 E (p+1))=0:=by
 apply lHx;intro v;apply lEr;simp only[lca,lza,lsa,c7,mS,ms,smul_sum,smul_smul]
 have e:∀ (f:Fin (p+3)->Fin (p+2)->c3 E p),(∑i:Fin (p+3),∑j:Fin (p+2),f i j) =(∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.1.val<=k.2.val),f k.1 k.2) +(∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.2.val < k.1.val),
    f k.1 k.2):=by
  intro f;rw[<-Finset.sum_product',Finset.univ_product_univ,<-sum_filter_add_sum_filter_not (s:=(univ:Fs (Fin (p+3)×Fin (p+2)))) (p:=fun k=>k.1.val<=k.2.val)];congr 1;apply fsc
  . ext k;simp[not_le]
  . intros;rfl
 rw[e];let g:(k:Fin (p+3)×Fin (p+2))->k∈(univ:Fs _).filter (fun k=>k.1.val<=k.2.val)->Fin (p+3)×Fin (p+2):=fun k d =>(k.2.succ,k.1.castPred (by simp only[mfl,mu,true_and] at d;intro a;have L:=ca Fin.val a;simp at L;omega))
 have w : (∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.1.val<=k.2.val),((-1:Q0)^k.1.val*(-1:Q0)^k.2.val) •single ((v∘k.1.succAbove)∘k.2.succAbove) (1:Q0)) =-(∑k∈(univ:Fs (Fin (p+3)×Fin (p+2))).filter (fun k=>k.2.val < k.1.val),((-1:Q0)^k.1.val*(-1:Q0)^k.2.val) •
     single ((v∘k.1.succAbove)∘k.2.succAbove) (1:Q0)):=by
  rw[<-sum_neg_distrib];refine sum_bij g ?_ ?_ ?_ ?_
  . intro k d;simp only[g,mfl,mu,true_and,val_succ,coe_castPred] at d ⊢;omega
  . intro o y l x t;simp only[g,Prod.mk.injEq] at t;have P:o.2=l.2:=Fin.succ_injective _ t.1;have Q:o.1=l.1:=(by ext;have:=ca Fin.val t.2;simp only[coe_castPred] at this;exact this);exact Prod.ext Q P
  . intro k d;simp only[mfl,mu,true_and] at d;have F:k.1≠0:=(by intro R;rw[R] at d;exact Nat.not_lt_zero _ d);refine⟨(k.2.castSucc,k.1.pred F),?_,?_⟩
    . simp only[mfl,mu,true_and,val_castSucc,Fin.val_pred];omega
    . ext <;> simp[g]
  . intro k d;simp only[mfl,mu,true_and] at d;have b:k.1≠Fin.last (p+2):=(by intro a;have L:=ca Fin.val a;simp at L;omega);let i:Fin (p+2):=k.1.castPred b;have c:i.castSucc=k.1:=Fin.castSucc_castPred k.1 b;have G:i<=k.2:=(by rw[le_iff_val_le_val];simpa[i] using d);have q:k.1.succAbove∘k.2.succAbove=k.2.succ.succAbove∘i.succAbove:=(by funext r;rw[<-c];have z:=SimplexCategory.δ_comp_δ (n:=p) G;exact (ca (fun f:SimplexCategory.Hom _ _=>f.toOrderHom r) z).symm);have h:(v∘k.1.succAbove)∘k.2.succAbove=(v∘k.2.succ.succAbove)∘i.succAbove:=(by funext r;exact ca v (congr_fun q r));dsimp only[g];rw[h,<-neg_smul];congr 1;have u:i.val=k.1.val:=coe_castPred _ _;rw[u,val_succ,pow_succ];ring
 rw[w,neg_add_cancel]
def d2 {E:Type}(b:E)(p:ℕ):c3 E p→ₗ[Q0]c3 E (p+1) :=lmapDomain Q0 Q0 (fun v:Fin (p+1)->E=>cons b v)
@[simp]
lemma d3 {E:Type}(b:E)(p:ℕ)(v:Fin (p+1)->E)(q:Q0) :
  d2 b p (single v q)=single (cons b v) q:=by
 simp[d2]
lemma d4 {E:Type}(b:E)(x:c3 E 0) :
  c6 E 0 (d2 b 0 x)=x-(c8 E x)•single (fun _:Fin 1=>b) 1:=by
 induction x using iLn with
 | zero=>simp
 | add a c d hc=>rw[ma,ma,ma,d,hc,add_smul];abel
 | single v q =>rw[<-sSo,ms,ms,d3,c7,ms,c9,Fin.sum_univ_two];simp only[val_zero,pow_zero,os,Fin.val_one,pow_one,neg_smul,smul_add,smul_neg,smul_eq_mul,mO,smul_single];have f:cons b v∘(0:Fin 2).succAbove=v:=(by funext r;fin_cases r;rfl);have e:cons b v∘(1:Fin 2).succAbove=fun _:Fin 1=>b:=(by funext r;fin_cases r;rfl);rw[f,e,sub_eq_add_neg]
lemma d5 {E:Type}(b:E)(p:ℕ)(x:c3 E (p+1)) :
  c6 E (p+1) (d2 b (p+1) x)=x-d2 b p (c6 E p x):=by
 induction x using iLn with
 | zero=>simp
 | add a c e hc=>rw[ma,ma,ma,ma,e,hc];abel
 | single v q =>
  rw[<-sSo,ms,ms,d3,c7,ms,ms,c7,mS];simp only[ms,d3];rw[Fin.sum_univ_succ];have f:cons b v∘(0:Fin (p+3)).succAbove=v:=(by funext r;simp[Fin.succAbove_zero]);rw[f,val_zero,pow_zero,os]
  have d:(∑i:Fin (p+2),(-1:Q0)^i.succ.val •single (cons b v∘i.succ.succAbove) (1:Q0)) =-(∑i:Fin (p+2),(-1:Q0)^i.val •
     single (cons b (v∘i.succAbove)) (1:Q0)):=by
   rw[<-sum_neg_distrib];apply fsc0;intro i _
   have hi:cons b v∘i.succ.succAbove=cons b (v∘i.succAbove):=by
    funext r
    cases r using cases with
    | zero=>simp[Fin.succ_succAbove_zero]
    | succ k=>simp[Fin.succ_succAbove_succ]
   rw[hi,val_succ,pow_succ,mul_neg,mO,neg_smul]
  rw[d,<-sub_eq_add_neg,smul_sub,smul_single,smul_eq_mul,mO]
def d6 {E:Type}[ACG E][Module J E]{p:ℕ}(v:Fin (p+1)->E):E :=((p+1:J)⁻¹)•∑i:Fin (p+1),v i
lemma d7 {E:Type} [ACG E] [Module J E] {p:ℕ}
  (v:Fin (p+1)->E):d6 v∈convexHull J (sRg v):=by
 have a:d6 v=univ.centerMass (fun _:Fin (p+1)=>(1:J)) v:=(by simp[d6,Finset.centerMass,sCo,cUn]);rw[a];exact univ.centerMass_mem_convexHull (fun _ _=>zero_le_one) (by simp[sCo,cUn];positivity) (fun i _=>mem_range_self i)
lemma d8 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F){p:ℕ}(v:Fin (p+1)->E) :
  A (d6 v)=d6 (A∘v):=by
 have a:(p+1:J)≠0:=(by positivity);have c:d6 v=((p+1:J)⁻¹•∑i:Fin (p+1),(v i-v 0)) +ᵥ v 0:=(by simp only[vadd_eq_add,d6,sSd,sCo,cUn,ccf,<-Nat.cast_smul_eq_nsmul J,Nat.cast_add,Nat.cast_one,smul_sub,smul_smul,inv_mul_cancel₀ a,os,sub_add_cancel]);have b:d6 (A∘v)=((p+1:J)⁻¹•∑i:Fin (p+1),(A (v i)-A (v 0))) +ᵥ A (v 0):=(by simp only[vadd_eq_add,d6,Function.comp_apply,sSd,sCo,cUn,ccf,<-Nat.cast_smul_eq_nsmul J,Nat.cast_add,Nat.cast_one,smul_sub,smul_smul,inv_mul_cancel₀ a,os,sub_add_cancel]);rw[c,b,A.map_vadd,ms,mS];congr 2;apply fsc0;intro i _;simpa[vsub_eq_sub] using A.linearMap_vsub (v i) (v 0)
def d9 (E:Type)[ACG E][Module J E] : ∀p:ℕ,c3 E p→ₗ[Q0]c3 E p
 | 0=>lI
 | p+1 =>
  lsum Q0 fun v =>lsr lI (d2 (d6 v) p (d9 E p (c6 E p (single v 1))))
@[simp]
lemma e1 (E:Type)[ACG E][Module J E](x:c3 E 0) : d9 E 0 x=x:=rfl
lemma e2 (E:Type)[ACG E][Module J E](p:ℕ)(v:Fin (p+2)->E) : d9 E (p+1) (single v 1) =
   d2 (d6 v) p (d9 E p (c6 E p (single v 1))):=by
 simp[d9]
lemma e3 (E:Type)[ACG E][Module J E] : ∀p:ℕ,(c6 E p).comp (d9 E (p+1))=(d9 E p).comp (c6 E p)
 | 0=>by
  apply lHx;intro v;apply lEr;simp only[lca,lsa,e2,e1];rw[d4];have a:c8 E (c6 E 0 (single v 1))=0 :=lcf (d0 E) (single v 1);rw[a,zs,sZ]
 | p+1=>by
  have e:=e3 E p;apply lHx;intro v;apply lEr;simp only[lca,lsa,e2];rw[d5];have b:c6 E p (d9 E (p+1) (c6 E (p+1) (single v 1)))=0:=(by have d:=lcf e (c6 E (p+1) (single v 1));simp only[lca] at d;rw[d];have c:=lcf (d1 E p) (single v 1);simp only[lca,lza] at c;rw[c,mz]);rw[b,mz,sZ]
def e4 (E:Type)[ACG E][Module J E] : ∀p:ℕ,c3 E p→ₗ[Q0]c3 E (p+1)
 | 0=>0
 | p+1 =>
  lsum Q0 fun v =>lsr lI (d2 (d6 v) (p+1) (d9 E (p+1) (single v 1)-single v 1 -e4 E p (c6 E p (single v 1))))
@[simp]
lemma e5 (E:Type)[ACG E][Module J E]:e4 E 0=0:=rfl
lemma e6 (E:Type)[ACG E][Module J E](p:ℕ)(v:Fin (p+2)->E) : e4 E (p+1) (single v 1) =d2 (d6 v) (p+1) (d9 E (p+1) (single v 1)-single v 1 -
     e4 E p (c6 E p (single v 1))):=by
 simp[e4]
lemma e7 (E:Type)[ACG E][Module J E] : ∀p:ℕ,∀x:c3 E (p+1),
   c6 E (p+1) (e4 E (p+1) x)+e4 E p (c6 E p x)=d9 E (p+1) x-x:=by
 intro p
 induction p with
 | zero =>
  intro x
  induction x using iLn with
  | zero=>simp
  | add a b h g =>
   simp only[ma] at h g ⊢
   have i:(c6 E 1 (e4 E 1 a)+c6 E 1 (e4 E 1 b)) +(e4 E 0 (c6 E 0 a)+e4 E 0 (c6 E 0 b)) =(c6 E 1 (e4 E 1 a)+e4 E 0 (c6 E 0 a)) +
     (c6 E 1 (e4 E 1 b)+e4 E 0 (c6 E 0 b)):=by abel
   rw[i,h,g];abel
  | single v q =>rw[<-sSo,ms,ms,ms,ms,ms,e6,e5,lza,sZ,d5];have c:=lcf (e3 E 0) (single v 1);simp only[lca,e1] at c;rw[mB,c,sS,mz,sZ,smul_zero,az,smul_sub]
 | succ p j =>
  intro x
  induction x using iLn with
  | zero=>simp
  | add a b h g =>
   simp only[ma] at h g ⊢
   have i:(c6 E (p+2) (e4 E (p+2) a)+c6 E (p+2) (e4 E (p+2) b)) +(e4 E (p+1) (c6 E (p+1) a)+e4 E (p+1) (c6 E (p+1) b)) =(c6 E (p+2) (e4 E (p+2) a)+e4 E (p+1) (c6 E (p+1) a)) +
     (c6 E (p+2) (e4 E (p+2) b)+e4 E (p+1) (c6 E (p+1) b)):=by abel
   rw[i,h,g];abel
  | single v q =>
   rw[<-sSo,ms,ms,ms,ms,ms,e6,d5];have c:=lcf (e3 E (p+1)) (single v 1);simp only[lca] at c;have f:=lcf (d1 E p) (single v 1);simp only[lca,lza] at f;have e:=j (c6 E (p+1) (single v 1));rw[f,mz,az] at e
   have d:c6 E (p+1) (d9 E (p+2) (single v 1)-single v 1 -
      e4 E (p+1) (c6 E (p+1) (single v 1)))=0:=by
    rw[mB,mB,c,e,sS]
   rw[d,mz,sZ,smul_sub,smul_sub,sub_add_cancel]
def e8 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F)(p:ℕ) : c3 E p→ₗ[Q0]c3 F p :=lmapDomain Q0 Q0 (fun v:Fin (p+1)->E=>A∘v)
@[simp]
lemma e9 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F)(p:ℕ)(v:Fin (p+1)->E)(q:Q0) :
  e8 A p (single v q)=single (A∘v) q:=by
 simp[e8]
lemma f3 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F)(p:ℕ) :
  (c6 F p).comp (e8 A (p+1))=(e8 A p).comp (c6 E p):=by
 apply lHx;intro v;apply lEr;simp only[lca,lsa,e9,c7,mS,ms];rfl
lemma f4 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F)(b:E)(p:ℕ)(x:c3 E p) :
  e8 A (p+1) (d2 b p x)=d2 (A b) p (e8 A p x):=by
 induction x using iLn with
 | zero=>simp
 | add a c e d=>rw[ma,ma,ma,ma,e,d]
 | single v q =>
  simp only[d3,e9];congr 1;funext r
  cases r using cases with
  | zero=>simp
  | succ k=>simp
lemma f5 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F) : ∀p:ℕ,(d9 F p).comp (e8 A p)=(e8 A p).comp (d9 E p)
 | 0=>rfl
 | p+1=>by
  have c:=f5 A p;apply lHx;intro v;apply lEr;simp only[lca,lsa,e9,e2];rw[f4,d8];congr 1;have b:=lcf c (c6 E p (single v 1));simp only[lca] at b;rw[<-b];have a:=lcf (f3 A p) (single v 1);simp only[lca,e9] at a;rw[<-a]
lemma f6 {E F:Type}[ACG E][Module J E][ACG F][Module J F](A:E →ᵃ[J] F) : ∀p:ℕ,(e4 F p).comp (e8 A p)=(e8 A (p+1)).comp (e4 E p)
 | 0=>by ext;simp
 | p+1=>by
  have d:=f6 A p;apply lHx;intro v;apply lEr;simp only[lca,lsa,e9,e6];rw[f4,d8];congr 1;rw[mB,mB,e9];have a:=lcf (f5 A (p+1)) (single v 1);simp only[lca,e9] at a;have c:=lcf d (c6 E p (single v 1));simp only[lca] at c;have b:=lcf (f3 A p) (single v 1);simp only[lca,e9] at b;rw[<-a,<-c,<-b]
lemma f7 {E:Type}{b:E}{p:ℕ}{x:c3 E p}{u:Fin (p+2)->E}(hu:u∈(d2 b p x).support) :
  ∃w∈x.support,u=cons b w:=by
 have c:u∈x.support.image (fun w:Fin (p+1)->E=>cons b w) :=mds hu;rcases mim.mp c with ⟨w,a,rfl⟩;exact⟨w,a,rfl⟩
lemma f8 {E:Type}[ACG E][Module J E] : ∀ (p:ℕ) (v:Fin (p+1)->E) (w:Fin (p+1)->E),w∈(d9 E p (single v 1)).support->∀j:Fin (p+1),w j∈convexHull J (sRg v)
 | 0,v,w,hw,j=>by
  rw[e1,ssn _ one_ne_zero,mSg] at hw;rw[hw];exact sch J (sRg v) (mem_range_self j)
 | p+1,v,w,hw,j=>by
  rw[e2] at hw;obtain⟨e,b,rfl⟩:=f7 hw;rw[c7,mS] at b;have d:=sfs b;rcases mbu.mp d with ⟨i,_,hi⟩;rw[ms] at hi;have c:=support_smul hi
  cases j using cases with
  | zero =>simp only[Fin.cons_zero];exact d7 v
  | succ k =>simp only[cons_succ];have a:=f8 p (v∘i.succAbove) e c k;exact convexHull_mono (by rintro _ ⟨r,rfl⟩;exact⟨i.succAbove r,rfl⟩) a
lemma f9 {E:Type}[ACG E][Module J E] : ∀ (p:ℕ) (v:Fin (p+1)->E) (w:Fin (p+2)->E),w∈(e4 E p (single v 1)).support->∀j:Fin (p+2),w j∈convexHull J (sRg v)
 | 0,v,w,hw,_=>by
  simp at hw
 | p+1,v,w,hw,j=>by
  rw[e6] at hw;obtain⟨g,d,rfl⟩:=f7 hw
  cases j using cases with
  | zero =>simp only[Fin.cons_zero];exact d7 v
  | succ k =>
   simp only[cons_succ];have b:=Finsupp.support_sub d;rcases Finset.mem_union.mp b with l | h
   . rcases Finset.mem_union.mp (Finsupp.support_sub l) with e | a
     . exact f8 (p+1) v g e k
     . rw[ssn _ one_ne_zero,mSg] at a;rw[a];exact sch J (sRg v) (mem_range_self k)
   . rw[c7,mS] at h;rcases mbu.mp (sfs h) with ⟨i,_,hi⟩;rw[ms] at hi;have f:=support_smul hi;have c:=f9 p (v∘i.succAbove) g f k;exact convexHull_mono (by rintro _ ⟨r,rfl⟩;exact⟨i.succAbove r,rfl⟩) c
def g0 {E:Type}[NormedAddCommGroup E]{p:ℕ}(v:Fin (p+1)->E):J :=univ.sup' Finset.univ_nonempty (fun ij:Fin (p+1)×Fin (p+1)=>‖v ij.1-v ij.2‖)
lemma g1 {E:Type}[NormedAddCommGroup E]{p:ℕ}(v:Fin (p+1)->E)(i j:Fin (p+1)) : ‖v i-v j‖<=g0 v :=Finset.le_sup' (fun ij:Fin (p+1)×Fin (p+1)=>‖v ij.1-v ij.2‖) (mu (i,j))
lemma g2 {E:Type}[NormedAddCommGroup E]{p:ℕ}(v:Fin (p+1)->E):0<=g0 v :=le_trans (nn _) (g1 v 0 0)
lemma g3 {E:Type}[NormedAddCommGroup E][NormedSpace J E]{p:ℕ}(v:Fin (p+1)->E)(x:E)(i:x∈convexHull J (sRg v)) :
  ‖d6 v-x‖<=((p:J)/(p+1:J))*g0 v:=by
 have e:∀a:Fin (p+1),‖d6 v-v a‖<=((p:J)/(p+1:J))*g0 v:=by
  intro a;have b:(0:J) < (p+1:J):=(by positivity);have d:d6 v-v a=((p+1:J)⁻¹)•∑c:Fin (p+1),(v c-v a):=(by simp only[d6,sSd,sCo,cUn,ccf,<-Nat.cast_smul_eq_nsmul J,Nat.cast_add,Nat.cast_one,smul_sub,smul_smul,inv_mul_cancel₀ b.ne',os]);rw[d,nSm,rNn (inv_nonneg.mpr b.le)]
  have f:‖∑c:Fin (p+1),(v c-v a)‖<=(p:J)*g0 v:=by
   calc ‖∑c:Fin (p+1),(v c-v a)‖
       = ‖∑c∈univ.erase a,(v c-v a)‖:=by congr 1;rw[<-aSe _ _ (mu a),sS,zA]
     _<=∑c∈univ.erase a,‖v c-v a‖:=norm_sum_le _ _
     _<=∑j∈univ.erase a,g0 v :=
           sLs fun c _=>g1 v c a
     _=(p:J)*g0 v:=by rw[sCo,card_erase_of_mem (mu a),cUn,ccf,Nat.add_sub_cancel,nsmul_eq_mul]
  calc (p+1:J)⁻¹*‖∑c:Fin (p+1),(v c-v a)‖
      ≤(p+1:J)⁻¹*((p:J)*g0 v) :=mll f (inv_nonneg.mpr b.le)
    _=((p:J)/(p+1:J))*g0 v:=by ring
 have g:convexHull J (sRg v) ⊆
   closedBall (d6 v) (((p:J)/(p+1:J))*g0 v):=by
  refine convexHull_min ?_ (convex_closedBall _ _);rintro _ ⟨a,rfl⟩;rw[mCb,dEq,norm_sub_rev];exact e a
 have h:=g i;rw[mCb,dEq,norm_sub_rev] at h;exact h
lemma g4 {E:Type}[NormedAddCommGroup E][NormedSpace J E] : ∀ (p:ℕ) (v:Fin (p+1)->E) (w:Fin (p+1)->E),w∈(d9 E p (single v 1)).support->g0 w<=((p:J)/(p+1:J))*g0 v
 | 0,v,w,hw=>by
  rw[e1,ssn _ one_ne_zero,mSg] at hw;rw[hw];have o:g0 v=0:=(by apply lA _ (g2 v);rw[g0,sup'_le_iff];rintro⟨i,j⟩ _;rw[Fin.eq_zero i,Fin.eq_zero j,sS,norm_zero]);rw[o,mZ]
 | p+1,v,w,hw=>by
  rw[e2] at hw;obtain⟨e,h,rfl⟩:=f7 hw;rw[c7,mS] at h;rcases mbu.mp (sfs h) with ⟨i,_,hi⟩;rw[ms] at hi;have g:=support_smul hi;have n:=g4 p (v∘i.succAbove) e g;have c:g0 (v∘i.succAbove)<=g0 v:=(by rw[g0,sup'_le_iff];rintro⟨a,b⟩ _;exact g1 v (i.succAbove a) (i.succAbove b));have f:(p:J)/(p+1:J)<=((p+1:ℕ):J)/((p+1:ℕ)+1:J):=(by push_cast;rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith);rw[g0,sup'_le_iff];rintro⟨a,b⟩ _
  cases a using cases with
  | zero =>
   cases b using cases with
   | zero=>simp;exact mNn (by positivity) (g2 v)
   | succ k =>simp only[Fin.cons_zero,cons_succ];have d:e k∈convexHull J (sRg v) :=convexHull_mono (by rintro _ ⟨r,rfl⟩;exact⟨i.succAbove r,rfl⟩) (f8 p (v∘i.succAbove) e g k);exact g3 v (e k) d
  | succ k =>
   cases b using cases with
   | zero =>simp only[Fin.cons_zero,cons_succ];rw[norm_sub_rev];have d:e k∈convexHull J (sRg v) :=convexHull_mono (by rintro _ ⟨r,rfl⟩;exact⟨i.succAbove r,rfl⟩) (f8 p (v∘i.succAbove) e g k);exact g3 v (e k) d
   | succ l =>
    simp only[cons_succ]
    calc ‖e k-e l‖<=g0 e:=g1 e k l
      _<=((p:J)/(p+1:J))*g0 (v∘i.succAbove):=n
      _<=(((p+1:ℕ):J)/((p+1:ℕ)+1:J))*g0 v :=
        mul_le_mul f c (g2 _) (by positivity)
lemma g5 {E:Type}[NormedAddCommGroup E][NormedSpace J E](p:ℕ)(k:ℕ)(v:Fin (p+1)->E)(w:Fin (p+1)->E)(f:w∈((d9 E p)^[k] (single v 1)).support) : (∀j:Fin (p+1),w j∈convexHull J (sRg v))/\
  g0 w<=((p:J)/(p+1:J))^k*g0 v:=by
 induction k generalizing w with
 | zero =>simp only[iterate_zero,id_eq,ssn _ one_ne_zero,mSg] at f;subst f;exact⟨fun j=>sch J _ (mem_range_self j),by simp⟩
 | succ k g =>
  rw[iSa] at f;set x:=(d9 E p)^[k] (single v 1);have d:x=∑u∈x.support,x u•single u 1:=(by ext u;simp[fsa2,fsa]);rw[d,mS] at f;rcases mbu.mp (sfs f) with ⟨u,hu,e⟩;rw[ms] at e;have c:=support_smul e;obtain⟨a,b⟩:=g u hu;constructor
  . intro j;have i:=f8 p u w c j;have h:convexHull J (sRg u)⊆convexHull J (sRg v) :=convexHull_min (by rintro _ ⟨r,rfl⟩;exact a r) (convex_convexHull J _);exact h i
  . calc g0 w
      ≤((p:J)/(p+1:J))*g0 u:=g4 p u w c
     _<=((p:J)/(p+1:J))*(((p:J)/(p+1:J))^k*g0 v) :=
       mll b (by positivity)
     _=((p:J)/(p+1:J))^(k+1)*g0 v:=by rw[pow_succ'];ring
end AffineChains
section SingularSubdivision
abbrev Amb (m:ℕ):Type:=Fin (m+1)->J
def g6 (m:ℕ):Fin (m+1)->Amb m :=fun i=>Pi.single i (1:J)
lemma g7 (m:ℕ) : convexHull J (sRg (g6 m))=stdSimplex J (Fin (m+1)) :=convexHull_rangle_single_eq_stdSimplex J (Fin (m+1))
def g8 (m p:ℕ):c3 (Amb m) p→ₗ[Q0]a9 (Sd m) p :=lsum Q0 fun v =>
  if h:∀j:Fin (p+1),v j∈stdSimplex J (Fin (m+1)) then
   lsr lI (single ⟨fun t=>⟨c4 v t,(convex_stdSimplex J (Fin (m+1))).sum_mem (fun j _=>t.property.1 j) t.property.2 (fun j _=>h j)⟩,(c4 v).continuous.subtype_mk _⟩ (1:Q0))
  else 0
lemma g9 (m p:ℕ)(v:Fin (p+1)->Amb m)(a:∀j,v j∈stdSimplex J (Fin (m+1))) : g8 m p (single v 1) =single ⟨fun t=>⟨c4 v t,(convex_stdSimplex J (Fin (m+1))).sum_mem (fun j _=>t.property.1 j) t.property.2 (fun j _=>a j)⟩,
     (c4 v).continuous.subtype_mk _⟩ (1:Q0):=by
 simp[g8,dif_pos a]
lemma h8 (m:ℕ) : g8 m m (single (g6 m) 1) =
   single (cI (Sd m)) (1:Q0):=by
 have b:∀j:Fin (m+1),g6 m j∈stdSimplex J (Fin (m+1)) :=fun j=>single_mem_stdSimplex J j;rw[g9 m m (g6 m) b];congr 1;ext t i;change (∑j:Fin (m+1),t.val j•Pi.single j (1:J)) i=t.val i;rw[Finset.sum_apply,sum_eq_single i]
 . simp
 . intro j _ a;simp[Pi.single_eq_of_ne (Ne.symm a)]
 . intro hi;exact absurd (mu i) hi
lemma h9 (m p:ℕ)(x:c3 (Amb m) (p+1))(c:∀v∈x.support,∀j,v j∈stdSimplex J (Fin (m+1))) :
  b0 (Sd m) p (g8 m (p+1) x)=g8 m p (c6 (Amb m) p x):=by
 have a:x=∑v∈x.support,x v•single v 1:=(by ext v;simp[fsa2,fsa]);rw[a,mS,mS,mS,mS];apply fsc0;intro v d;rw[ms,ms,ms,ms];congr 1;have b:=c v d;rw[g9 m (p+1) v b,b1,c7,mS];apply fsc0;intro i _;rw[ms,g9 m p (v∘i.succAbove) (fun k=>b (i.succAbove k))];congr 2;ext t j;exact congr_fun (ca (fun f:C(Sd p,Amb m)=>f t) (c5 v i)) j
def i3 {p:ℕ}(i:Fin (p+2)):Amb p →ᵃ[J] Amb (p+1) :=(FunOnFinite.linearMap J J (SimplexCategory.δ i).toOrderHom).toAffineMap
lemma i4 {p:ℕ}(i:Fin (p+2)) :
  i3 i∘g6 p=g6 (p+1)∘i.succAbove:=by
 funext k j;change (FunOnFinite.linearMap J J (SimplexCategory.δ i).toOrderHom (Pi.single k (1:J))) j =(Pi.single (M:=fun _=>J) (i.succAbove k) (1:J)) j;rw[FunOnFinite.linearMap_apply_apply];have f:∀r:Fin (p+1),(SimplexCategory.δ i).toOrderHom r=i.succAbove r:=fun _=>rfl;simp_rw[f]
 by_cases a:i.succAbove k=j
 . subst a;rw[Pi.single_eq_same,sum_eq_single k]
   . simp
   . intro b _ c;simp[Pi.single_eq_of_ne c]
   . intro e;exact absurd (by simp) e
 . rw[Pi.single_eq_of_ne (Ne.symm a),sum_eq_zero];intro b d;simp only[mfl,mu,true_and] at d;have c:b≠k:=fun h=>a (h ▸ d);simp[Pi.single_eq_of_ne c]
lemma i5 {p q:ℕ}(i:Fin (p+2))(x:c3 (Amb p) q)(d:∀v∈x.support,∀j,v j∈stdSimplex J (Fin (p+1))) : (SC.m (a4 i)).f q (g8 p q x) =
   g8 (p+1) q (e8 (i3 i) q x):=by
 have b:x=∑v∈x.support,x v•single v 1:=(by ext v;simp[fsa2,fsa]);rw[b,mS,mS,mS,mS];apply fsc0;intro v e;rw[ms,ms,ms,ms];congr 1;have c:=d v e;have a:∀j,(i3 i∘v) j∈stdSimplex J (Fin (p+2)):=fun j =>(a4 i ⟨v j,c j⟩).property;rw[g9 p q v c,SC.ms0,e9,g9 (p+1) q (i3 i∘v) a];congr 1;ext t r;change (FunOnFinite.linearMap J J (SimplexCategory.δ i).toOrderHom (∑j,t.val j•v j)) r =(∑j,t.val j•FunOnFinite.linearMap J J (SimplexCategory.δ i).toOrderHom (v j)) r;rw[mS];simp_rw[ms]
def i6 (p:ℕ):a9 (Sd p) p :=g8 p p (d9 (Amb p) p (single (g6 p) 1))
def i7 (p:ℕ):a9 (Sd p) (p+1) :=g8 p (p+1) (e4 (Amb p) p (single (g6 p) 1))
lemma i8:i6 0=single (cI (Sd 0)) (1:Q0):=by rw[i6,e1,h8]
lemma i9:i7 0=0:=by simp[i7]
lemma j0 (p:ℕ) : b0 (Sd (p+1)) p (i6 (p+1)) =
   ∑i:Fin (p+2),(-1:Q0)^i.val•(SC.m (a4 i)).f p (i6 p):=by
 have d:∀v∈(d9 (Amb (p+1)) (p+1) (single (g6 (p+1)) 1)).support,
   ∀j,v j∈stdSimplex J (Fin (p+2)):=by
  intro v e j;rw[<-g7 (p+1)];exact f8 (p+1) (g6 (p+1)) v e j
 rw[i6,h9 (p+1) p _ d];have b:=lcf (e3 (Amb (p+1)) p) (single (g6 (p+1)) 1);simp only[lca] at b;rw[b,c7,mS,mS];apply fsc0;intro i _;rw[ms,ms];congr 1
 have a:∀v∈(d9 (Amb p) p (single (g6 p) 1)).support,
   ∀j,v j∈stdSimplex J (Fin (p+1)):=by
  intro v e j;rw[<-g7 p];exact f8 p (g6 p) v e j
 rw[i6,i5 i _ a];have c:=lcf (f5 (i3 i) p) (single (g6 p) 1);simp only[lca,e9] at c;rw[<-c,i4]
lemma j1 (p:ℕ) : b0 (Sd (p+1)) (p+1) (i7 (p+1)) +∑i:Fin (p+2),(-1:Q0)^i.val•(SC.m (a4 i)).f (p+1) (i7 p) =
   i6 (p+1)-single (cI (Sd (p+1))) (1:Q0):=by
 have b:∀v∈(e4 (Amb (p+1)) (p+1) (single (g6 (p+1)) 1)).support,
   ∀j,v j∈stdSimplex J (Fin (p+2)):=by
  intro v e j;rw[<-g7 (p+1)];exact f9 (p+1) (g6 (p+1)) v e j
 have a:∀v∈(e4 (Amb p) p (single (g6 p) 1)).support,
   ∀j,v j∈stdSimplex J (Fin (p+1)):=by
  intro v e j;rw[<-g7 p];exact f9 p (g6 p) v e j
 have d:(∑i:Fin (p+2),(-1:Q0)^i.val•(SC.m (a4 i)).f (p+1) (i7 p)) =
   g8 (p+1) (p+1) (e4 (Amb (p+1)) p (c6 (Amb (p+1)) p (single (g6 (p+1)) 1))):=by
  rw[c7,mS,mS];apply fsc0;intro i _;rw[ms,ms];congr 1;rw[i7,i5 i _ a];have c:=lcf (f6 (i3 i) p) (single (g6 p) 1);simp only[lca,e9] at c;rw[<-c,i4]
 rw[i7,h9 (p+1) (p+1) _ b,d,<-ma,e7 (Amb (p+1)) p (single (g6 (p+1)) 1),mB];rw[<-i6,h8]
def j2 (X:Type)[TS X]:QM (SC X) (SC X) where
 f p:=lsum Q0 fun b=>lsr lI ((SC.m b).f p (i6 p))
 comm p:=by apply lHx;intro b;apply lEr;simp only[lca,lsa,lSg,sra,lia,os];have a:=lcf ((SC.m b).comm p) (i6 (p+1));simp only[lca] at a;rw[a,j0,mS,b1,mS];apply fsc0;intro i _;simp only[ms,lSg,sra,lia,os];congr 1;have c:=ca (fun φ:QM (SC (Sd p)) (SC X)=>φ.f p (i6 p)) (SC.mc b (a4 i));exact c.symm
@[simp]
lemma j3 {X:Type}[TS X](p:ℕ)(a:C(Sd p,X)) :
  (j2 X).f p (single a 1)=(SC.m a).f p (i6 p):=by
 simp[j2]
@[simp]
lemma j4 {X:Type}[TS X](x:a9 X 0) :
  (j2 X).f 0 x=x:=by
 induction x using iLn with
 | zero=>simp
 | add a b e d=>rw[ma,e,d]
 | single c q =>rw[<-sSo,ms,j3,i8,SC.ms0];change q•single c (1:Q0)=q•single c (1:Q0);rfl
lemma j5 {X Y:Type}[TS X][TS Y](f:C(X,Y)) :
  (j2 Y).comp (SC.m f)=(SC.m f).comp (j2 X):=by
 apply QM.ext;funext p;apply lHx;intro b;apply lEr;simp only[QM.comp,lca,lsa];rw[SC.ms0,j3,j3];have a:=ca (fun φ:QM (SC (Sd p)) (SC Y)=>φ.f p (i6 p)) (SC.mc f b);simpa only [QM.comp,lca] using a
def j6 (X:Type)[TS X](p:ℕ) : a9 X p→ₗ[Q0]a9 X (p+1) :=lsum Q0 fun a=>lsr lI ((SC.m a).f (p+1) (i7 p))
lemma j7 (X:Type)[TS X]:j6 X 0=0:=by apply lHx;intro a;apply lEr;simp[j6,i9]
def j8 (X:Type)[TS X] : QH (j2 X) (QM.id (SC X)) where
 h:=j6 X
 comm_zero x:=by change b0 X 0 (j6 X 0 x)=(j2 X).f 0 x-x;rw[j7,lza,mz,j4,sS]
 comm_succ p x:=by
  induction x using iLn with
  | zero=>simp
  | add a b j g =>
   simp only[ma] at j g ⊢
   have k:(b0 X (p+1) (j6 X (p+1) a)+b0 X (p+1) (j6 X (p+1) b)) +(j6 X p (b0 X p a)+j6 X p (b0 X p b)) =(b0 X (p+1) (j6 X (p+1) a)+j6 X p (b0 X p a)) +
     (b0 X (p+1) (j6 X (p+1) b)+j6 X p (b0 X p b)):=by abel
   rw[k,j,g];abel
  | single d q =>
   rw[<-sSo,ms,ms,ms,ms,ms,ms,<-smul_add,<-smul_sub];congr 1;simp only[j6,lSg,sra,lia,os,QM.id,j3];have c:=lcf ((SC.m d).comm (p+1)) (i7 (p+1));simp only[lca] at c;rw[c]
   have e:j6 X p (b0 X p (single d 1)) =(SC.m d).f (p+1)
      (∑i:Fin (p+2),(-1:Q0)^i.val•(SC.m (a4 i)).f (p+1) (i7 p)):=by
    rw[b1,mS,mS];apply fsc0;intro i _;simp only[j6,ms,lSg,sra,lia,os];congr 1;have f:=ca (fun φ:QM (SC (Sd p)) (SC X)=>φ.f (p+1) (i7 p)) (SC.mc d (a4 i));exact f
   change (SC.m d).f (p+1) (b0 (Sd (p+1)) (p+1) (i7 (p+1))) +j6 X p (b0 X p (single d 1)) =(j2 X).f (p+1) (single d 1)-single d 1;rw[e,<-ma,j1 p,mB,SC.ms0,j3];rfl
lemma j9 {X:Type}[TS X](p:ℕ)(a:C(Sd p,X)) :
  (j8 X).h p (single a 1)=(SC.m a).f (p+1) (i7 p):=by
 simp[j8,j6]
lemma k0 {X:Type}[TS X](p k:ℕ)(q:C(Sd p,X)) : ((j2 X).f p)^[k] (single q 1) =
   (SC.m q).f p (g8 p p ((d9 (Amb p) p)^[k] (single (g6 p) 1))):=by
 induction k generalizing q with
 | zero =>simp only[iterate_zero,id_eq,h8];rw[SC.ms0,ContinuousMap.comp_id]
 | succ k F =>
  rw[iSa,iSa,F];set x:=(d9 (Amb p) p)^[k] (single (g6 p) 1);have h:∀w∈x.support,∀j,w j∈stdSimplex J (Fin (p+1)):=(by intro w z j;rw[<-g7 p];exact (g5 p k (g6 p) w z).1 j);have e:=ca (fun φ:QM (SC (Sd p)) (SC X) =>φ.f p (g8 p p x)) (j5 q);simp only[QM.comp,lca] at e;rw[e];congr 1;have g:x=∑w∈x.support,x w•single w 1:=(by ext w;simp[fsa2,fsa]);rw[g,mS,mS,mS,mS];apply fsc0;intro w z;rw[ms,ms,ms,ms];congr 1;have n:=h w z;rw[g9 p p w n,j3,i6]
  let A:Amb p →ᵃ[J] Amb p :=
   (∑j:Fin (p+1),(LinearMap.proj (R:=J) j).smulRight (w j)).toAffineMap
  have a:∀y:Amb p,A y=∑j:Fin (p+1),y j•w j:=(by intro y;simp[A,LinearMap.sum_apply])
  have b:A∘g6 p=w:=by
   funext k;simp only[Function.comp_apply,a,g6];rw[sum_eq_single k]
   . simp
   . intro j _ s;simp[Pi.single_eq_of_ne s]
   . intro L;exact absurd (mu k) L
  have i:∀u∈(d9 (Amb p) p (single (g6 p) 1)).support,
    ∀j,u j∈stdSimplex J (Fin (p+1)):=by
   intro u hu j;rw[<-g7 p];exact f8 p (g6 p) u hu j
  have d:∀y:c3 (Amb p) p,(∀u∈y.support,∀j,u j∈stdSimplex J (Fin (p+1)))->(SC.m ⟨fun t=>⟨c4 w t,(convex_stdSimplex J (Fin (p+1))).sum_mem (fun j _=>t.property.1 j) t.property.2 (fun j _=>n j)⟩,(c4 w).continuous.subtype_mk _⟩).f p (g8 p p y) =
     g8 p p (e8 A p y):=by
   intro y G;have f:y=∑u∈y.support,y u•single u 1:=(by ext u;simp[fsa2,fsa]);rw[f,mS,mS,mS,mS];apply fsc0;intro u hu;rw[ms,ms,ms,ms];congr 1;have o:=G u hu;have v:∀j,(A∘u) j∈stdSimplex J (Fin (p+1)):=(by intro j;rw[Function.comp_apply,a];exact (convex_stdSimplex J (Fin (p+1))).sum_mem (fun r _=>(o j).1 r) (o j).2 (fun r _=>n r));rw[g9 p p u o,SC.ms0,e9,g9 p p (A∘u) v];congr 1;ext t r;simp only[ContinuousMap.comp_apply,ContinuousMap.coe_mk,c4,Function.comp_apply,a];change (∑x,(∑j,t.val j•u j) x•w x) r=(∑j,t.val j•∑x,u j x•w x) r;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum];rw[sum_comm];apply fsc0;intro l _;apply fsc0;intro j _;ring
  rw[d _ i];have c:=lcf (f5 A p) (single (g6 p) 1);simp only[lca,e9] at c;rw[<-c,b]
def k1 {X:Type}[TS X](U V:Set X)(p:ℕ) : Submodule Q0 (a9 X p) :=Submodule.span Q0 {c|∃a:C(Sd p,X),(sRg a⊆U\/sRg a⊆V)/\
  c=single a 1}
lemma k2 {X:Type}[TS X](U V:Set X)(p:ℕ)(c:a9 X p) :
  c∈k1 U V p<->∀d∈c.support,sRg d⊆U\/sRg d⊆V:=by
 constructor
 . intro hc;refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
   . rintro _ ⟨d,e,rfl⟩ f b;rw[ssn _ one_ne_zero,mSg] at b;exact b ▸ e
   . intro f b;simp at b
   . intro x y _ _ i j f b;rcases Finset.mem_union.mp (Finsupp.support_add b) with h | h
     . exact i f h
     . exact j f h
   . intro a x _ i f b;exact i f (support_smul b)
 . intro hc;have g:c=∑d∈c.support,c d•single d 1:=(by ext d;simp[fsa2,fsa]);rw[g];exact Submodule.sum_mem _ fun d e =>Submodule.smul_mem _ _ (Submodule.subset_span ⟨d,hc d e,rfl⟩)
lemma k3 {X:Type}[TS X](U V:Set X)(p:ℕ){c:a9 X (p+1)}(hc:c∈k1 U V (p+1)) :
  b0 X p c∈k1 U V p:=by
 rw[k2] at hc ⊢;intro l e;have d:c=∑g∈c.support,c g•single g 1:=(by ext g;simp[fsa2,fsa]);rw[d,mS] at e;rcases mbu.mp (sfs e) with ⟨g,h,b⟩;rw[ms] at b;have a:=support_smul b;rw[b1] at a;rcases mbu.mp (sfs a) with ⟨i,_,hi⟩;have f:=support_smul hi;rw[ssn _ one_ne_zero,mSg] at f;subst f;rcases hc g h with k | j
 . left;rintro _ ⟨t,rfl⟩;exact k ⟨a4 i t,rfl⟩
 . right;rintro _ ⟨t,rfl⟩;exact j ⟨a4 i t,rfl⟩
abbrev SB (X:Type)[TS X](U V:Set X):QC where
 obj p:=k1 U V p
 d p:=(b0 X p).restrict (fun _ hc=>k3 U V p hc)
 d_comp_d p:=by apply lEx;intro x;apply se;change b0 X p (b0 X (p+1) x.val)=0;exact lcf (b2 X p) x.val
def SB.incl (X:Type)[TS X](U V:Set X) : QM (SB X U V) (SC X) where
 f p:=(k1 U V p).subtype
 comm _:=rfl
lemma k4 {X:Type}[TS X]{U:Set X}{p:ℕ}{d:C(Sd p,X)}(b:sRg d⊆U){c:C(Sd p,X)}(a:c∈((j2 X).f p (single d 1)).support) :
  sRg c⊆U:=by
 rw[j3] at a;have f:c∈(i6 p).support.image (fun e=>d.comp e):=mds a;rcases mim.mp f with ⟨e,_,rfl⟩;rintro _ ⟨t,rfl⟩;exact b ⟨e t,rfl⟩
lemma k5 {X:Type}[TS X]{U:Set X}{p:ℕ}{d:C(Sd p,X)}(b:sRg d⊆U){c:C(Sd (p+1),X)}(a:c∈((j8 X).h p (single d 1)).support) :
  sRg c⊆U:=by
 rw[j9] at a;have f:c∈(i7 p).support.image (fun e=>d.comp e):=mds a;rcases mim.mp f with ⟨e,_,rfl⟩;rintro _ ⟨t,rfl⟩;exact b ⟨e t,rfl⟩
lemma k6 {X:Type}[TS X](U V:Set X)(p:ℕ){c:a9 X p}(hc:c∈k1 U V p) :
  (j2 X).f p c∈k1 U V p:=by
 rw[k2] at hc ⊢;intro j e;have d:c=∑f∈c.support,c f•single f 1:=(by ext f;simp[fsa2,fsa]);rw[d,mS] at e;rcases mbu.mp (sfs e) with ⟨f,g,b⟩;rw[ms] at b;have a:=support_smul b;rcases hc f g with i | h
 . left;exact k4 i a
 . right;exact k4 h a
lemma k7 {X:Type}[TS X](U V:Set X)(p:ℕ){c:a9 X p}(hc:c∈k1 U V p) :
  (j8 X).h p c∈k1 U V (p+1):=by
 rw[k2] at hc ⊢;intro j e;have d:c=∑f∈c.support,c f•single f 1:=(by ext f;simp[fsa2,fsa]);rw[d,mS] at e;rcases mbu.mp (sfs e) with ⟨f,g,b⟩;rw[ms] at b;have a:=support_smul b;rcases hc f g with i | h
 . left;exact k5 i a
 . right;exact k5 h a
def k8 {X:Type}[TS X](U V:Set X){p:ℕ}(b:C(Sd p,X))(k:ℕ):Prop :=∀a∈(((j2 X).f p)^[k] (single b 1)).support,sRg a⊆U\/sRg a⊆V
lemma k9 {X:Type}[TS X]{U V:Set X}{p:ℕ}{b:C(Sd p,X)}{k l:ℕ}(a:k<=l)(d:k8 U V b k) :
  k8 U V b l:=by
 obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le a
 induction m with
 | zero=>simpa using d
 | succ m c =>rw[k8,<-Nat.add_assoc,iSa,<-k2];exact k6 U V p ((k2 U V p _).mpr (c (Nat.le_add_right k m)))
lemma l0 {X:Type}[TS X]{U V:Set X}(hU:iO U)(Z:iO V)(y:U∪V=Set.univ){p:ℕ}(i:C(Sd p,X)) :
  ∃k:ℕ,k8 U V i k:=by
 have u:ICp (Set.univ:Set (Sd p)):=isCompact_univ
 have h:(Set.univ:Set (Sd p))⊆⋃b:Bool,if b then i⁻¹' U else i⁻¹' V:=by
  intro t _;have ht:i t∈U∪V:=(by rw[y];trivial);rcases ht with P | h2
  . exact miU.mpr ⟨true,P⟩
  . exact miU.mpr ⟨false,h2⟩
 obtain⟨L,g,v⟩:=lebesgue_number_lemma_of_metric u (c:=fun b:Bool=>if b then i⁻¹' U else i⁻¹' V) (fun b=>by cases b <;> [exact Z.preimage i.continuous;exact hU.preimage i.continuous])
  h
 have f:((p:J)/(p+1:J)) < 1:=(by rw[div_lt_one (by positivity)];linarith);have e:0<=((p:J)/(p+1:J)):=(by positivity)
 have n:Filter.Tendsto (fun k:ℕ=>((p:J)/(p+1:J))^k*g0 (g6 p))
   Filter.atTop (nhds (0*g0 (g6 p))) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one e f).mul_const _
 rw[zM] at n;obtain⟨k,Y⟩:=(n.eventually (gt_mem_nhds g)).exists;refine⟨k,fun W z=>?_⟩;rw[k0] at z;have P:W∈(g8 p p ((d9 (Amb p) p)^[k] (single (g6 p) 1))).support.image (fun Q=>i.comp Q):=mds z;rcases mim.mp P with ⟨Q,F,rfl⟩;set x:=(d9 (Amb p) p)^[k] (single (g6 p) 1);have q:x=∑w∈x.support,x w•single w 1:=(by ext w;simp[fsa2,fsa]);rw[q,mS] at F;rcases mbu.mp (sfs F) with ⟨w,R,G⟩;rw[ms] at G;have l:=support_smul G;have d:∀j,w j∈stdSimplex J (Fin (p+1)):=(by intro j;rw[<-g7 p];exact (g5 p k (g6 p) w R).1 j);rw[g9 p p w d,ssn _ one_ne_zero,mSg] at l;subst l;have s:g0 w < L:=lt_of_le_of_lt (g5 p k (g6 p) w R).2 Y;let o:Sd p:=⟨w 0,d 0⟩
 have a:sRg (⟨fun t=>⟨c4 w t,(convex_stdSimplex J (Fin (p+1))).sum_mem (fun j _=>t.property.1 j) t.property.2 (fun j _=>d j)⟩,
   (c4 w).continuous.subtype_mk _⟩:C(Sd p,Sd p))⊆ball o L:=by
  rintro _ ⟨t,rfl⟩;rw[mmb];change ‖c4 w t-w 0‖ < L;have r:c4 w t-w 0=∑j:Fin (p+1),t.val j•(w j-w 0):=(by simp only[c4,ContinuousMap.coe_mk,smul_sub,sSd,<-sum_smul,t.property.2,os]);rw[r]
  calc ‖∑j:Fin (p+1),t.val j•(w j-w 0)‖
      ≤∑j:Fin (p+1),‖t.val j•(w j-w 0)‖:=norm_sum_le _ _
    _=∑j:Fin (p+1),t.val j*‖w j-w 0‖:=by apply fsc0;intro j _;rw[nSm,rNn (t.property.1 j)]
    _<=∑j:Fin (p+1),t.val j*g0 w :=
        sLs fun j _ =>mll (g1 w j 0) (t.property.1 j)
    _=g0 w:=by rw[<-sum_mul,t.property.2,oM]
    _ < L:=s
 obtain⟨b,T⟩:=v o (smu _)
 cases b with
 | true =>
  left
  rintro _ ⟨t,rfl⟩;exact T (a ⟨t,rfl⟩)
 | false =>
  right
  rintro _ ⟨t,rfl⟩;exact T (a ⟨t,rfl⟩)
def l1 {X:Type}[TS X](U V:Set X) : ∀ {p:ℕ},C(Sd p,X)->ℕ->Prop
 | 0,σ,k=>k8 U V σ k
 | _+1,σ,k=>k8 U V σ k/\∀i,l1 U V (σ.comp (a4 i)) k
lemma l2 {X:Type}[TS X]{U V:Set X} : ∀ {p:ℕ} {σ:C(Sd p,X)} {k l:ℕ},k<=l->l1 U V σ k->l1 U V σ l
 | 0,_,_,_,hkl,hk=>k9 hkl hk
 | _+1,_,_,_,hkl,⟨hk,hfaces⟩ =>
   ⟨k9 hkl hk,fun i=>l2 hkl (hfaces i)⟩
lemma l3 {X:Type}[TS X]{U V:Set X} : ∀ {p:ℕ} {σ:C(Sd p,X)},(sRg σ⊆U\/sRg σ⊆V)->l1 U V σ 0
 | 0,σ,hσ=>by
  intro b a;simp only[iterate_zero,id_eq,ssn _ one_ne_zero,mSg] at a;exact a ▸ hσ
 | _+1,σ,hσ=>by
  refine⟨?_,fun i=>l3 ?_⟩
  . intro b a;simp only[iterate_zero,id_eq,ssn _ one_ne_zero,mSg] at a;exact a ▸ hσ
  . rcases hσ with d | c
    . left;rintro _ ⟨t,rfl⟩;exact d ⟨a4 i t,rfl⟩
    . right;rintro _ ⟨t,rfl⟩;exact c ⟨a4 i t,rfl⟩
lemma l4 {X:Type}[TS X]{U V:Set X}(g:iO U)(f:iO V)(a:U∪V=Set.univ) : ∀ {p:ℕ} (d:C(Sd p,X)),∃k:ℕ,l1 U V d k
 | 0,d=>l0 g f a d
 | p+1,d=>by
  obtain⟨e,c⟩:=l0 g f a d;have b:∀i:Fin (p+2),∃k:ℕ,l1 U V (d.comp (a4 i)) k :=fun i=>l4 g f a (d.comp (a4 i));choose kf hkf using b;let k:=max e (univ.sup kf);refine⟨k,k9 (le_max_left _ _) c,fun i =>l2 (le_trans (le_sup (mu i)) (le_max_right _ _)) (hkf i)⟩
def l5 {X:Type}[TS X]{U V:Set X}(d:iO U)(c:iO V)(a:U∪V=Set.univ){p:ℕ}(b:C(Sd p,X)):ℕ :=Nat.find (l4 d c a b)
lemma l6 {X:Type}[TS X]{U V:Set X}(d:iO U)(c:iO V)(a:U∪V=Set.univ){p:ℕ}(b:C(Sd p,X)) : l1 U V b (l5 d c a b) :=Nat.find_spec (l4 d c a b)
lemma l7 {X:Type}[TS X]{U V:Set X}(d:iO U)(c:iO V)(a:U∪V=Set.univ){p:ℕ}(b:C(Sd (p+1),X))(i:Fin (p+2)) : l5 d c a (b.comp (a4 i))<=l5 d c a b :=Nat.find_min' (l4 d c a (b.comp (a4 i))) ((l6 d c a b).2 i)
lemma l8 {X:Type}[TS X]{U V:Set X}(e:iO U)(d:iO V)(a:U∪V=Set.univ){p:ℕ}{c:C(Sd p,X)}(b:sRg c⊆U\/sRg c⊆V) : l5 e d a c=0 :=Nat.eq_zero_of_le_zero (Nat.find_min' _ (l3 b))
lemma l9 {X:Type}[TS X]{U V:Set X}(e:iO U)(d:iO V)(b:U∪V=Set.univ)(c:C(Sd 0,X)) :
  l5 e d b c=0:=by
 apply l8;let a:Sd 0:=Classical.arbitrary (Sd 0);have ht:c a∈U∪V:=(by rw[b];trivial);rcases ht with g | f
 . left;rintro _ ⟨t,rfl⟩;rw[sse t a];exact g
 . right;rintro _ ⟨t,rfl⟩;rw[sse t a];exact f
lemma m0 {X:Type}[TS X]{U V:Set X}{p:ℕ}{a:C(Sd p,X)}{k:ℕ}(h:l1 U V a k) :
  k8 U V a k:=by
 cases p with
 | zero=>exact h
 | succ _=>exact h.1
lemma m1 {X:Type}[TS X](p k:ℕ)(x:a9 X (p+1)) : b0 X (p+1) (∑j∈frg k,(j8 X).h (p+1) (((j2 X).f (p+1))^[j] x)) +(∑j∈frg k,(j8 X).h p (((j2 X).f p)^[j] (b0 X p x))) =
   ((j2 X).f (p+1))^[k] x-x:=by
 induction k with
 | zero=>simp
 | succ k f =>
  rw[sum_range_succ,sum_range_succ,ma];have b:=(j8 X).comm_succ p (((j2 X).f (p+1))^[k] x)
  have a:∀j (y:a9 X (p+1)),
    b0 X p (((j2 X).f (p+1))^[j] y)=((j2 X).f p)^[j] (b0 X p y):=by
   intro j
   induction j with
   | zero=>intro y;rfl
   | succ j e =>intro y;rw[iSa,iSa];have hc:=lcf ((j2 X).comm p) (((j2 X).f (p+1))^[j] y);simp only[lca] at hc;rw[hc,e]
  rw[a k x] at b;have c:((j2 X).f (p+1))^[k+1] x =(j2 X).f (p+1) (((j2 X).f (p+1))^[k] x):=iSa _ _ _;rw[c];change (b0 X (p+1) _+b0 X (p+1) _)+(_+_)=_
  have d:(b0 X (p+1) (∑j∈frg k,(j8 X).h (p+1) (((j2 X).f (p+1))^[j] x)) +b0 X (p+1) ((j8 X).h (p+1) (((j2 X).f (p+1))^[k] x))) +((∑j∈frg k,(j8 X).h p (((j2 X).f p)^[j] (b0 X p x))) +(j8 X).h p (((j2 X).f p)^[k] (b0 X p x))) =(b0 X (p+1) (∑j∈frg k,(j8 X).h (p+1) (((j2 X).f (p+1))^[j] x)) +(∑j∈frg k,(j8 X).h p (((j2 X).f p)^[j] (b0 X p x)))) +(b0 X (p+1) ((j8 X).h (p+1) (((j2 X).f (p+1))^[k] x)) +
    (j8 X).h p (((j2 X).f p)^[k] (b0 X p x))):=by abel
  rw[d,f,b];simp only[QM.id,lia];abel
lemma m2 {X:Type}[TS X]{U V:Set X}(z:iO U)(w:iO V)(d:U∪V=Set.univ) : ∃ (ρ:QM (SC X) (SB X U V)),ρ.comp (SB.incl X U V)=QM.id (SB X U V)/\
   Ne0 (QH ((SB.incl X U V).comp ρ) (QM.id (SC X))):=by
 let D:∀p:ℕ,a9 X p→ₗ[Q0]a9 X (p+1):=fun p =>lsum Q0 fun e =>lsr lI (∑j∈frg (l5 z w d e),(j8 X).h p (((j2 X).f p)^[j] (single e 1)))
 have l:∀p (e:C(Sd p,X)),D p (single e 1) =∑j∈frg (l5 z w d e),
     (j8 X).h p (((j2 X).f p)^[j] (single e 1)):=by
  intro p e;simp[D]
 have v:D 0=0:=(by apply lHx;intro e;apply lEr;simp[l,l9])
 let h:∀p:ℕ,a9 X p→ₗ[Q0]a9 X p:=fun p =>
  match p with
  | 0=>lI
  | p+1=>lI+(b0 X (p+1)).comp (D (p+1))+(D p).comp (b0 X p)
 have o:∀p (x:a9 X p),h p x∈k1 U V p:=by
  intro p x
  induction x using iLn with
  | zero=>rw[mz];exact Submodule.zero_mem _
  | add a b ha hb=>rw[ma];exact Submodule.add_mem _ ha hb
  | single e q =>
   rw[<-sSo,ms];apply Submodule.smul_mem
   cases p with
   | zero =>rw[k2];intro τ Y;simp only[h,lia,ssn _ one_ne_zero,mSg] at Y;rw[Y];have h0:=m0 (l6 z w d e);rw[l9] at h0;exact h0 e (by simp)
   | succ p =>
    change single e 1+b0 X (p+1) (D (p+1) (single e 1)) +D p (b0 X p (single e 1))∈k1 U V (p+1);rw[l];have T:=m1 p (l5 z w d e) (single e 1)
    have Q:single e 1 +b0 X (p+1) (∑j∈frg (l5 z w d e),(j8 X).h (p+1) (((j2 X).f (p+1))^[j] (single e 1))) +D p (b0 X p (single e 1)) =((j2 X).f (p+1))^[l5 z w d e] (single e 1) +(D p (b0 X p (single e 1)) -∑j∈frg (l5 z w d e),
        (j8 X).h p (((j2 X).f p)^[j] (b0 X p (single e 1)))):=by
     have h1:b0 X (p+1) (∑j∈frg (l5 z w d e),(j8 X).h (p+1) (((j2 X).f (p+1))^[j] (single e 1))) =((j2 X).f (p+1))^[l5 z w d e] (single e 1) -single e 1 -∑j∈frg (l5 z w d e),
        (j8 X).h p (((j2 X).f p)^[j] (b0 X p (single e 1))):=by
      rw[<-T];abel
     rw[h1];abel
    rw[Q];apply Submodule.add_mem
    . rw[k2];exact m0 (l6 z w d e)
    ·
     have u:D p (b0 X p (single e 1)) -∑j∈frg (l5 z w d e),(j8 X).h p (((j2 X).f p)^[j] (b0 X p (single e 1))) =∑i:Fin (p+2),(-1:Q0)^i.val •(∑j∈frg (l5 z w d (e.comp (a4 i))),(j8 X).h p (((j2 X).f p)^[j] (single (e.comp (a4 i)) 1)) -∑j∈frg (l5 z w d e),
          (j8 X).h p (((j2 X).f p)^[j] (single (e.comp (a4 i)) 1))):=by
      rw[b1,mS]
      have W:∀j,(j8 X).h p (((j2 X).f p)^[j] (∑i:Fin (p+2),(-1:Q0)^i.val•single (e.comp (a4 i)) 1)) =∑i:Fin (p+2),(-1:Q0)^i.val •
         (j8 X).h p (((j2 X).f p)^[j] (single (e.comp (a4 i)) 1)):=by
       intro j
       have F:∀ (s:Fs (Fin (p+2))) (g:Fin (p+2)->a9 X p),
         ((j2 X).f p)^[j] (∑i∈s,g i)=∑i∈s,((j2 X).f p)^[j] (g i):=by
        intro s g
        induction j with
        | zero=>rfl
        | succ j f0 =>
         calc ((j2 X).f p)^[j+1] (∑i∈s,g i)
             = (j2 X).f p (((j2 X).f p)^[j] (∑i∈s,g i)) :=iSa _ _ _
           _=(j2 X).f p (∑i∈s,((j2 X).f p)^[j] (g i)):=by rw[f0]
           _=∑i∈s,(j2 X).f p (((j2 X).f p)^[j] (g i)):=mS _ _ _
           _=∑i∈s,((j2 X).f p)^[j+1] (g i):=by apply fsc0;intro i _;exact (iSa _ _ _).symm
       have t:∀ (k:ℕ) (c:Q0) (y:a9 X p),
         ((j2 X).f p)^[k] (c•y)=c•((j2 X).f p)^[k] y:=by
        intro k c y
        induction k with
        | zero=>rfl
        | succ k c0 =>
         calc ((j2 X).f p)^[k+1] (c•y)
             = (j2 X).f p (((j2 X).f p)^[k] (c•y)) :=iSa _ _ _
           _=(j2 X).f p (c•((j2 X).f p)^[k] y):=by rw[c0]
           _=c•(j2 X).f p (((j2 X).f p)^[k] y):=ms _ _ _
           _=c•((j2 X).f p)^[k+1] y:=by congr 1;exact (iSa _ _ _).symm
       rw[F,mS];apply fsc0;intro i _;rw[t j,ms]
      simp_rw[W,ms,l];rw[sum_comm,<-sSd];apply fsc0;intro i _;rw[<-smul_sum,<-smul_sub]
     rw[u];apply Submodule.sum_mem;intro i _;apply Submodule.smul_mem;have f2:=l7 z w d e i
     have r:∀ (f:ℕ->a9 X (p+1)) (a b:ℕ),a<=b->(∑j∈frg a,f j)-(∑j∈frg b,f j) =
       -(∑j∈Finset.Ico a b,f j):=by
      intro f a b h2;have G:=Finset.sum_range_add_sum_Ico f h2;rw[<-G];abel
     rw[r _ _ _ f2];apply Submodule.neg_mem;apply Submodule.sum_mem;intro j hj;rw[Finset.mem_Ico] at hj;apply k7;rw[k2];exact k9 hj.1 (m0 (l6 z w d (e.comp (a4 i))))
 let ρ:QM (SC X) (SB X U V) :=
  { f:=fun p=>(h p).codRestrict (k1 U V p) (o p)
    comm:=fun p=>by
     apply lEx;intro x;apply se;change b0 X p (h (p+1) x)=h p (b0 X p x)
     cases p with
     | zero =>simp only[h,LinearMap.add_apply,lia,lca,v,lza,az,ma];have Z:=lcf (b2 X 0) (D 1 x);simp only[lca,lza] at Z;rw[Z,az]
     | succ p =>
      simp only[h,LinearMap.add_apply,lia,lca,ma];have P:=lcf (b2 X (p+1)) (D (p+2) x);have L:=lcf (b2 X p) x;simp only[lca,lza] at P L;rw[P,L,mz,az,az] }
 refine⟨ρ,?_,⟨⟨D,?_,?_⟩⟩⟩
 ·
  apply QM.ext;funext p;apply lEx;intro x;apply se;change h p x.val=x.val;have n:∀ {q:ℕ} (c:a9 X q),c∈k1 U V q->D q c=0:=(by intro q c hc;rw[k2] at hc;have R:c=∑e∈c.support,c e•single e 1:=(by ext e;simp[fsa2,fsa]);rw[R,mS];apply sum_eq_zero;intro e f1;rw[ms,l,l8 z w d (hc e f1)];simp)
  cases p with
  | zero=>rfl
  | succ p =>simp only[h,LinearMap.add_apply,lia,lca];rw[n x.val x.property,mz,az,n (b0 X p x.val) (k3 U V p x.property),az]
 ·
  intro x;simp[v,ρ,h,SB.incl,QM.comp,QM.id]
 ·
  intro p x;change b0 X (p+1) (D (p+1) x)+D p (b0 X p x) =(x+b0 X (p+1) (D (p+1) x)+D p (b0 X p x))-x;abel
def SB.HEquiv {X:Type}[TS X]{U V:Set X}(e:iO U)(d:iO V)(b:U∪V=Set.univ)(n:ℕ) :
  (SB X U V).H n≃ₗ[Q0](SC X).H n:=by
 let h:=m2 e d b;let c:=cc h;have a:=ccs h;refine QM.hQ (SB.incl X U V) c ?_ a.2.some n;rw[a.1];exact⟨fun _=>0,fun _=>by simp[QM.id],fun _ _=>by simp[QM.id]⟩
abbrev QC.prod (C D:QC):QC where
 obj n:=C.obj n×D.obj n
 d n:=(C.d n).prodMap (D.d n)
 d_comp_d n:=by apply lEx;rintro⟨x,y⟩;change (C.d n (C.d (n+1) x),D.d n (D.d (n+1) y))=(0,0);have b:=lcf (C.d_comp_d n) x;have a:=lcf (D.d_comp_d n) y;exact Prod.ext b a
def QC.H_prod (C D:QC)(n:ℕ) :
  (C.prod D).H n≃ₗ[Q0]C.H n×D.H n:=by
 let d:QM (C.prod D) C:=⟨fun _=>LinearMap.fst Q0 _ _,fun _=>rfl⟩;let c:QM (C.prod D) D:=⟨fun _=>LinearMap.snd Q0 _ _,fun _=>rfl⟩;let b:QM C (C.prod D):=⟨fun _=>LinearMap.inl Q0 _ _,fun _=>by apply lEx;intro x;ext <;> simp⟩;let a:QM D (C.prod D):=⟨fun _=>LinearMap.inr Q0 _ _,fun _=>by apply lEx;intro x;ext <;> simp⟩
 refine LinearEquiv.ofLinear ((d.HM n).prod (c.HM n)) (((b.HM n).comp (LinearMap.fst Q0 _ _))+((a.HM n).comp (LinearMap.snd Q0 _ _)))
  ?_ ?_
 . apply lEx;rintro⟨x,y⟩;obtain⟨z,rfl⟩:=C.kS n x;obtain⟨w,rfl⟩:=D.kS n y;apply Prod.ext
   . change (d.HM n) ((b.HM n) (C.kH n z)+(a.HM n) (D.kH n w))=C.kH n z;rw[ma,QM.hM,QM.hM,QM.hM,QM.hM];have e:(C.kH n ⟨0,Submodule.zero_mem _⟩)=0:=mz _;change C.kH n z+C.kH n ⟨0,Submodule.zero_mem _⟩=C.kH n z;rw[e,az]
   . change (c.HM n) ((b.HM n) (C.kH n z)+(a.HM n) (D.kH n w))=D.kH n w;rw[ma,QM.hM,QM.hM,QM.hM,QM.hM];have e:(D.kH n ⟨0,Submodule.zero_mem _⟩)=0:=mz _;change D.kH n ⟨0,Submodule.zero_mem _⟩+D.kH n w=D.kH n w;rw[e,zA]
 . apply lEx;intro x;obtain⟨z,rfl⟩:=(C.prod D).kS n x;change (b.HM n) ((d.HM n) ((C.prod D).kH n z)) +(a.HM n) ((c.HM n) ((C.prod D).kH n z))=(C.prod D).kH n z;rw[QM.hM,QM.hM,QM.hM,QM.hM,<-ma];apply ca ((C.prod D).kH n);apply se;change (z.val.1,(0:D.obj n))+((0:C.obj n),z.val.2)=z.val;ext <;> simp
def m3 {X:Type}[TS X](U V:Set X) : QM (SC (U∩V:Set X)) ((SC U).prod (SC V)) where
 f p :=((SC.m (⟨fun x=>⟨x.1,x.2.1⟩,cs1 _⟩:C(↥(U∩V),U))).f p).prod (-((SC.m (⟨fun x=>⟨x.1,x.2.2⟩,cs1 _⟩:C(↥(U∩V),V))).f p))
 comm p:=by
  apply lEx;intro x;let b:C(↥(U∩V),U):=⟨fun y=>⟨y.1,y.2.1⟩,cs1 _⟩;let a:C(↥(U∩V),V):=⟨fun y=>⟨y.1,y.2.2⟩,cs1 _⟩;have d:b0 U p ((SC.m b).f (p+1) x)=(SC.m b).f p (b0 (U∩V:Set X) p x) :=lcf ((SC.m b).comm p) x;have c:b0 V p ((SC.m a).f (p+1) x)=(SC.m a).f p (b0 (U∩V:Set X) p x) :=lcf ((SC.m a).comm p) x;apply Prod.ext
  . exact d
  . change b0 V p (-((SC.m a).f (p+1) x))=-((SC.m a).f p (b0 (U∩V:Set X) p x));rw[map_neg,c]
def m4 {X:Type}[TS X](U V:Set X)(p:ℕ) : a9 U p×a9 V p→ₗ[Q0]a9 X p :=((SC.m (⟨val,csv⟩:C(U,X))).f p).comp (LinearMap.fst Q0 _ _) +((SC.m (⟨val,csv⟩:C(V,X))).f p).comp (LinearMap.snd Q0 _ _)
lemma m5 {X:Type}[TS X](U V:Set X)(p:ℕ)(e:a9 U p×a9 V p) :
  m4 U V p e∈k1 U V p:=by
 apply Submodule.add_mem
 . rw[k2];intro d a;have c:=mds a;rcases mim.mp c with ⟨b,_,rfl⟩
   left;rintro _ ⟨t,rfl⟩;exact (b t).property
 . rw[k2];intro d a;have c:=mds a;rcases mim.mp c with ⟨b,_,rfl⟩
   right;rintro _ ⟨t,rfl⟩;exact (b t).property
def m6 {X:Type}[TS X](U V:Set X) : QM ((SC U).prod (SC V)) (SB X U V) where
 f p:=(m4 U V p).codRestrict (k1 U V p) (m5 U V p)
 comm p:=by apply lEx;rintro⟨a,b⟩;apply se;let d:C(U,X):=⟨val,csv⟩;let c:C(V,X):=⟨val,csv⟩;have g:b0 X p ((SC.m d).f (p+1) a)=(SC.m d).f p (b0 U p a) :=lcf ((SC.m d).comm p) a;have e:b0 X p ((SC.m c).f (p+1) b)=(SC.m c).f p (b0 V p b) :=lcf ((SC.m c).comm p) b;change b0 X p ((SC.m d).f (p+1) a+(SC.m c).f (p+1) b) =(SC.m d).f p (b0 U p a)+(SC.m c).f p (b0 V p b);rw[ma,g,e]
lemma m7 {X:Type}[TS X](U V:Set X) :
  QE (m3 U V) (m6 U V):=by
 have g:∀ {A:Set X} (p:ℕ),
   Function.Injective ((SC.m (⟨val,csv⟩:C(A,X))).f p):=by
  intro A p
  exact mapDomain_injective (fun s q h=>by
   ext t;exact ca (fun f:C(Sd p,X)=>f t) h)
 constructor
 . intro p x y T;have Z:=ca Prod.fst T
   exact mapDomain_injective (fun s q h=>by
    ext t;exact ca (fun f:C(Sd p,U)=>(f t).val) h) Z
 . intro p ⟨c,hc⟩;rw[k2] at hc
   let a:a9 U p :=
    lsum Q0 (fun d:C(Sd p,X) =>
     if h:sRg d⊆U then
      lsr (lI:Q0→ₗ[Q0]Q0) (single ⟨fun t=>⟨d t,h ⟨t,rfl⟩⟩,d.continuous.subtype_mk _⟩ (1:Q0))
     else 0) c
   let b:a9 V p :=
    lsum Q0 (fun d:C(Sd p,X) =>
     if h:¬ sRg d⊆U then
      if hV:sRg d⊆V then
       lsr (lI:Q0→ₗ[Q0]Q0) (single ⟨fun t=>⟨d t,hV ⟨t,rfl⟩⟩,d.continuous.subtype_mk _⟩ (1:Q0))
      else 0
     else 0) c
   refine⟨(a,b),se ?_⟩;change (SC.m (⟨val,csv⟩:C(U,X))).f p a +(SC.m (⟨val,csv⟩:C(V,X))).f p b=c;have n:c=∑d∈c.support,c d•single d 1:=(by ext d;simp[fsa2,fsa]);dsimp only[a,b]
   conv_lhs=>rw[n]
   conv_rhs=>rw[n]
   rw[mS,mS,mS,mS,<-sAd];apply fsc0;intro d j;simp only[ms,lSg]
   by_cases e:sRg d⊆U
   . simp only[dif_pos e,dif_neg (not_not.mpr e),sra,lia,os,lza,mz,smul_zero,az];rw[SC.ms0];rfl
   . have u:sRg d⊆V:=(hc d j).resolve_left e;simp only[dif_neg e,dif_pos e,dif_pos u,lza,mz,smul_zero,zA,sra,lia,os];rw[SC.ms0];rfl
 . intro p;ext ⟨a,b⟩;simp only[LinearMap.mem_range,mKr];constructor
   . rintro⟨z,hz⟩;rw[<-hz];apply se;change (SC.m (⟨val,csv⟩:C(U,X))).f p ((SC.m (⟨fun x=>⟨x.1,x.2.1⟩,cs1 _⟩:C(↥(U∩V),U))).f p z) +(SC.m (⟨val,csv⟩:C(V,X))).f p (-((SC.m (⟨fun x=>⟨x.1,x.2.2⟩,cs1 _⟩:C(↥(U∩V),V))).f p z))=0;rw[map_neg];have l:=ca (fun φ:QM (SC (U∩V:Set X)) (SC X)=>φ.f p z) (SC.mc (⟨val,csv⟩:C(U,X)) (⟨fun x=>⟨x.1,x.2.1⟩,cs1 _⟩:C(↥(U∩V),U)));have k:=ca (fun φ:QM (SC (U∩V:Set X)) (SC X)=>φ.f p z) (SC.mc (⟨val,csv⟩:C(V,X)) (⟨fun x=>⟨x.1,x.2.2⟩,cs1 _⟩:C(↥(U∩V),V)));dsimp only[QM.comp,lca] at l k;rw[<-l,<-k];exact add_neg_cancel _
   . intro W
     have F:(SC.m (⟨val,csv⟩:C(U,X))).f p a =
       (SC.m (⟨val,csv⟩:C(V,X))).f p (-b):=by
      have h0:(SC.m (⟨val,csv⟩:C(U,X))).f p a +(SC.m (⟨val,csv⟩:C(V,X))).f p b=0 :=ca val W;rw[map_neg];exact eq_neg_of_add_eq_zero_left h0
     have Y:∀d∈a.support,∀t:Sd p,(d t).val∈V:=by
      intro d j t;let v:C(Sd p,X):=(⟨val,csv⟩:C(U,X)).comp d
      have o:v∈((SC.m (⟨val,csv⟩:C(U,X))).f p a).support:=by
       rw[mem_support_iff];change Finsupp.mapDomain (fun G=>(⟨val,csv⟩:C(U,X)).comp G) a v≠0
       rw[Finsupp.mapDomain_apply (fun P L h=>by
        ext r;exact ca (fun f:C(Sd p,X)=>f r) h)]
       exact mem_support_iff.mp j
      rw[F] at o;rcases mim.mp (mds o) with ⟨G,_,Q⟩;have ht:(G t).val=(d t).val:=ca (fun f:C(Sd p,X)=>f t) Q;rw[<-ht];exact (G t).property
     let z:a9 (U∩V:Set X) p :=
      lsum Q0 (fun d:C(Sd p,U) =>
       if h:∀t:Sd p,(d t).val∈V then
        lsr (lI:Q0→ₗ[Q0]Q0) (single ⟨fun t=>⟨(d t).val,(d t).property,h t⟩,(cc1 d.continuous).subtype_mk _⟩ (1:Q0))
       else 0) a
     have w:(SC.m (⟨fun x=>⟨x.1,x.2.1⟩,cs1 _⟩:C(↥(U∩V),U))).f p z=a:=by
      have i:a=∑d∈a.support,a d•single d 1:=(by ext d;simp[fsa2,fsa]);dsimp only[z]
      conv_lhs=>rw[i]
      conv_rhs=>rw[i]
      rw[mS,mS];apply fsc0;intro d j;simp only[ms,lSg,dif_pos (Y d j),sra,lia,os];rw[SC.ms0];rfl
     have R:-((SC.m (⟨fun x=>⟨x.1,x.2.2⟩,cs1 _⟩:C(↥(U∩V),V))).f p z)=b:=(by apply neg_injective;rw[neg_neg];apply g (A:=V) p;rw[<-F,<-w];have l:=ca (fun φ:QM (SC (U∩V:Set X)) (SC X)=>φ.f p z) (SC.mc (⟨val,csv⟩:C(U,X)) (⟨fun x=>⟨x.1,x.2.1⟩,cs1 _⟩:C(↥(U∩V),U)));have k:=ca (fun φ:QM (SC (U∩V:Set X)) (SC X)=>φ.f p z) (SC.mc (⟨val,csv⟩:C(V,X)) (⟨fun x=>⟨x.1,x.2.2⟩,cs1 _⟩:C(↥(U∩V),V)));dsimp only[QM.comp,lca] at l k;rw[<-l,<-k];rfl);exact⟨z,Prod.ext w R⟩
lemma m8 {X:Type}[TS X]{U V:Set X}(t:iO U)(s:iO V)(h:U∪V=Set.univ)(N:ℕ)(o:∀k≤ N,FiniteDimensional Q0 ((SC U).H k))(n:∀k≤ N,FiniteDimensional Q0 ((SC V).H k))(p:∀k≤ N,FiniteDimensional Q0 ((SC (U∩V:Set X)).H k))(q:SS ((SC X).H (N+1))) : (∀k≤ N,FiniteDimensional Q0 ((SC X).H k))/\(∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC X).H k):ℤ)) +(∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC (U∩V:Set X)).H k):ℤ)) =(∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC U).H k):ℤ)) +
  (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC V).H k):ℤ)):=by
 have l:=m7 U V;have a:∀k≤ N,FiniteDimensional Q0 (((SC U).prod (SC V)).H k):=fun k c=>(by have:=o k c;have:=n k c;exact (QC.H_prod (SC U) (SC V) k).symm.finiteDimensional)
 have g:∀k≤ N,FiniteDimensional Q0 ((SB X U V).H k):=fun k c=>by
  cases k with
  | zero =>
   have:=a 0 c;exact Module.Finite.of_surjective ((m6 U V).HM 0) l.s0
  | succ m =>
   have:=a (m+1) c;have:=p m (Nat.le_of_succ_le c);exact a3 ((m6 U V).HM (m+1)) (l.delta m) (l.eC m)
 have r:∀k≤ N,FiniteDimensional Q0 ((SC X).H k):=fun k c=>(by have:=g k c;exact (SB.HEquiv t s h k).finiteDimensional);have e:SS ((SB X U V).H (N+1)) :=(SB.HEquiv t s h (N+1)).toEquiv.subsingleton;have i:=l.ea N p a g e;refine⟨r,?_⟩;have j:∀k,finrank Q0 ((SB X U V).H k)=finrank Q0 ((SC X).H k) :=fun k=>(SB.HEquiv t s h k).finrank_eq
 have f:∀k≤ N,finrank Q0 (((SC U).prod (SC V)).H k) =
   finrank Q0 ((SC U).H k)+finrank Q0 ((SC V).H k):=by
  intro k c;have:=o k c;have:=n k c;rw[(QC.H_prod (SC U) (SC V) k).finrank_eq,Module.finrank_prod]
 have b : (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 (((SC U).prod (SC V)).H k):ℤ)) =(∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC U).H k):ℤ)) +
   (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC V).H k):ℤ)):=by
  rw[<-sAd];apply fsc0;intro k c;rw[mRg] at c;rw[f k (Nat.lt_succ_iff.mp c)];push_cast;ring
 have d : (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SB X U V).H k):ℤ)) =
   (∑k∈frg (N+1),(-1:ℤ)^k*(finrank Q0 ((SC X).H k):ℤ)):=by
  apply fsc0;intro k _;rw[j k]
 rw[b,d] at i;linarith
lemma m9 {X:Type}[TS X]{U V:Set X}(l:iO U)(k:iO V)(c:U∪V=Set.univ){n:ℕ}(i:SS ((SC U).H (n+1)))(h:SS ((SC V).H (n+1)))(j:SS ((SC (U∩V:Set X)).H n)) :
  SS ((SC X).H (n+1)):=by
 have b:=m7 U V
 have f:SS ((SB X U V).H (n+1)):=by
  refine⟨fun x y=>?_⟩;have e:b.delta n (x-y)=0:=sse _ _;have a:x-y∈ker (b.delta n):=e;rw[<-b.eC n] at a;rcases a with ⟨w,g⟩
  have d:w=0:=by
   haveI:SS (((SC U).prod (SC V)).H (n+1)) :=(QC.H_prod (SC U) (SC V) (n+1)).toEquiv.subsingleton
   exact sse w 0
  rw[d,mz] at g;exact sub_eq_zero.mp g.symm
 exact (SB.HEquiv l k c (n+1)).symm.toEquiv.subsingleton
def n0 {X:Type}[TS X](A:Set X)(p:ℕ):Submodule Q0 (a9 X p) :=range ((SC.m (⟨val,csv⟩:C(A,X))).f p)
lemma n1 {X:Type}[TS X](A:Set X)(p:ℕ){c:a9 X (p+1)}(hc:c∈n0 A (p+1)) :
  b0 X p c∈n0 A p:=by
 rcases hc with ⟨a,rfl⟩;refine⟨b0 A p a,?_⟩;exact (lcf ((SC.m ⟨val,csv⟩).comm p) a).symm
abbrev RC (X:Type)[TS X](A:Set X):QC where
 obj p:=a9 X p ⧸ n0 A p
 d p:=mapQ (n0 A (p+1)) (n0 A p) (b0 X p) (fun _ hc=>n1 A p hc)
 d_comp_d p:=by apply lEx;intro q;obtain⟨x,rfl⟩:=smq _ q;change mkQ (n0 A p) (b0 X p (b0 X (p+1) x))=0;have a:=lcf (b2 X p) x;simp only[lca,lza] at a;rw[a,mz]
def RC.mk (X:Type)[TS X](A:Set X) : QM (SC X) (RC X A) where
 f p:=mkQ (n0 A p)
 comm _:=rfl
lemma RC.sE (X:Type)[TS X](A:Set X) :
  QE (SC.m (⟨val,csv⟩:C(A,X))) (RC.mk X A):=by
 constructor
 . intro p
   exact mapDomain_injective (fun b a h=>by
    ext t;exact ca (fun f:C(Sd p,X)=>f t) h)
 . intro p;exact smq _
 . intro p;exact (ker_mkQ _).symm
def RC.map {X Y:Type}[TS X][TS Y]{A:Set X}{B:Set Y}(f:C(X,Y))(e:Set.MapsTo f A B) : QM (RC X A) (RC Y B) where
 f p:=mapQ (n0 A p) (n0 B p) ((SC.m f).f p) (by rintro _ ⟨a,rfl⟩;let d:C(A,B):=⟨fun x=>⟨f x.1,e x.2⟩,(f.continuous.comp csv).subtype_mk _⟩;refine⟨(SC.m d).f p a,?_⟩;have c:=ca (fun φ:QM (SC A) (SC Y)=>φ.f p a) (SC.mc f (⟨val,csv⟩:C(A,X)));have b:=ca (fun φ:QM (SC A) (SC Y)=>φ.f p a) (SC.mc (⟨val,csv⟩:C(B,Y)) d);dsimp only[QM.comp,lca] at c b;rw[<-c,<-b];rfl)
 comm p:=by apply lEx;intro q;obtain⟨x,rfl⟩:=smq _ q;change mkQ _ (b0 Y p ((SC.m f).f (p+1) x)) =mkQ _ ((SC.m f).f p (b0 X p x));have hc:=lcf ((SC.m f).comm p) x;simp only[lca] at hc;rw[hc]
lemma n2 {X:Type}[TS X]{U V:Set X}(hU:iO U)(hV:iO V)(h6:U∪V=Set.univ)(n:ℕ) : Bijective ((RC.map (A:={v:V|v.val∈U}) (B:=U)
    ⟨val,csv⟩ (fun _ hv=>hv)).HM n):=by
 let j:Set V:={v:V|v.val∈U}
 let W:QM (SC U) (SB X U V) :=
  { f:=fun p=>((SC.m (⟨val,csv⟩:C(U,X))).f p).codRestrict
     (k1 U V p) (by
      intro a;rw[k2];intro τ f0;rcases mim.mp (mds f0) with ⟨P,_,rfl⟩
      left;rintro _ ⟨t,rfl⟩;exact (P t).property)
    comm:=fun p=>by
     apply lEx;intro a;apply se;exact lcf ((SC.m ⟨val,csv⟩).comm p) a }
 let p0:QM (SC V) (SB X U V) :=
  { f:=fun p=>((SC.m (⟨val,csv⟩:C(V,X))).f p).codRestrict
     (k1 U V p) (by
      intro b;rw[k2];intro τ f0;rcases mim.mp (mds f0) with ⟨P,_,rfl⟩
      right;rintro _ ⟨t,rfl⟩;exact (P t).property)
    comm:=fun p=>by
     apply lEx;intro b;apply se;exact lcf ((SC.m ⟨val,csv⟩).comm p) b }
 have d:∀p (c:(SB X U V).obj p),∃b:a9 V p,c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p b ∈
    n0 U p:=by
  intro p c;obtain⟨⟨a,b⟩,v0⟩:=(m7 U V).surj p c;refine⟨b,a,?_⟩;have h5:(SC.m (⟨val,csv⟩:C(U,X))).f p a +(SC.m (⟨val,csv⟩:C(V,X))).f p b=c.val :=ca val v0;rw[<-h5];abel
 have Q:∀p (i g:a9 V p),(SC.m (⟨val,csv⟩:C(V,X))).f p (i-g)∈n0 U p->
   i-g∈n0 j p:=by
  intro p i g ⟨a,ha⟩
  have h4:∀P∈(i-g).support,∀t:Sd p,(P t).val∈U:=by
   intro P h3 t;let i2:C(Sd p,X):=(⟨val,csv⟩:C(V,X)).comp P
   have f2:i2∈((SC.m (⟨val,csv⟩:C(V,X))).f p (i-g)).support:=by
    rw[mem_support_iff];change Finsupp.mapDomain (fun τ=>(⟨val,csv⟩:C(V,X)).comp τ) (i-g) i2≠0
    rw[Finsupp.mapDomain_apply (fun r1 r0 h=>by
     ext r;exact ca (fun f:C(Sd p,X)=>f r) h)]
    exact mem_support_iff.mp h3
   rw[<-ha] at f2;rcases mim.mp (mds f2) with ⟨τ,_,f0⟩;have ht:(τ t).val=(P t).val:=ca (fun f:C(Sd p,X)=>f t) f0;rw[<-ht];exact (τ t).property
  let z:a9 j p :=
   lsum Q0 (fun P:C(Sd p,V) =>
    if h:∀t:Sd p,(P t).val∈U then
     lsr (lI:Q0→ₗ[Q0]Q0) (single ⟨fun t=>⟨P t,h t⟩,P.continuous.subtype_mk _⟩ (1:Q0))
    else 0) (i-g)
  refine⟨z,?_⟩
  have f1:i-g=∑P∈(i-g).support,(i-g) P•single P 1:=by
   ext P
   by_cases h:i P-g P=0 <;> simp[h,fsa]
  dsimp only[z]
  conv_lhs=>rw[f1]
  conv_rhs=>rw[f1]
  rw[mS,mS];apply fsc0;intro P h3;simp only[ms,lSg,dif_pos (h4 P h3),sra,lia,os];rw[SC.ms0];rfl
 let R:∀p,(SB X U V).obj p→ₗ[Q0](RC V j).obj p:=fun p =>
  { toFun:=fun c=>(RC.mk V j).f p (cc (d p c))
    map_add':=fun u s=>by
     let i:=cc (d p u);let g:=cc (d p s);let o:=cc (d p (u+s));have h1:u.val-(SC.m (⟨val,csv⟩:C(V,X))).f p i∈n0 U p :=ccs (d p u);have h2:s.val-(SC.m (⟨val,csv⟩:C(V,X))).f p g∈n0 U p :=ccs (d p s);have w0:(u+s).val-(SC.m (⟨val,csv⟩:C(V,X))).f p o∈n0 U p :=ccs (d p (u+s));change mkQ (n0 j p) o =mkQ (n0 j p) i+mkQ (n0 j p) g;rw[<-ma,<-sub_eq_zero,<-mB,mQa,qmk];apply Q p o (i+g)
     have G:(SC.m (⟨val,csv⟩:C(V,X))).f p (o-(i+g)) =(u.val-(SC.m (⟨val,csv⟩:C(V,X))).f p i) +(s.val-(SC.m (⟨val,csv⟩:C(V,X))).f p g) -
       ((u+s).val-(SC.m (⟨val,csv⟩:C(V,X))).f p o):=by
      have h7:(u+s).val=u.val+s.val:=rfl;rw[mB,ma,h7];abel
     rw[G];exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) w0
    map_smul':=fun r c=>by
     let b:=cc (d p c);let br:=cc (d p (r•c));have h1:c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p b∈n0 U p :=ccs (d p c);have hr:(r•c).val-(SC.m (⟨val,csv⟩:C(V,X))).f p br∈n0 U p :=ccs (d p (r•c));change mkQ (n0 j p) br=r•mkQ (n0 j p) b;rw[<-ms,<-sub_eq_zero,<-mB,mQa,qmk];apply Q p br (r•b)
     have G:(SC.m (⟨val,csv⟩:C(V,X))).f p (br-r•b) =r•(c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p b) -
       ((r•c).val-(SC.m (⟨val,csv⟩:C(V,X))).f p br):=by
      have hrc:(r•c).val=r•c.val:=rfl;rw[mB,ms,hrc,smul_sub];abel
     rw[G];exact Submodule.sub_mem _ (Submodule.smul_mem _ r h1) hr }
 have e:∀p (c:(SB X U V).obj p) (b:a9 V p),c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p b∈n0 U p->
   R p c=(RC.mk V j).f p b:=by
  intro p c b hb;let T:=cc (d p c);have h0:c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p T∈n0 U p :=ccs (d p c);change mkQ (n0 j p) T=mkQ (n0 j p) b;rw[<-sub_eq_zero,<-mB,mQa,qmk];apply Q p T b
  have G:(SC.m (⟨val,csv⟩:C(V,X))).f p (T-b) =(c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p b) -
    (c.val-(SC.m (⟨val,csv⟩:C(V,X))).f p T):=by
   rw[mB];abel
  rw[G];exact Submodule.sub_mem _ hb h0
 let Y:QM (SB X U V) (RC V j) :=
  { f:=R
    comm:=fun p=>by
     apply lEx;intro c;obtain⟨b,hb⟩:=d (p+1) c;simp only[lca];rw[e (p+1) c b hb]
     have u0:((SB X U V).d p c).val -
       (SC.m (⟨val,csv⟩:C(V,X))).f p (b0 V p b)∈n0 U p:=by
      have c0:=lcf ((SC.m (⟨val,csv⟩:C(V,X))).comm p) b;simp only[lca] at c0;change b0 X p c.val-(SC.m _).f p (b0 V p b)∈n0 U p;rw[<-c0,<-mB];exact n1 U p hb
     rw[e p ((SB X U V).d p c) (b0 V p b) u0];rfl }
 have l:QE W Y:=by
  constructor
  . intro p i1 i0 ha;have h1:(SC.m (⟨val,csv⟩:C(U,X))).f p i1 =(SC.m (⟨val,csv⟩:C(U,X))).f p i0:=ca val ha
    exact mapDomain_injective (fun t0 r2 h=>by
     ext t;exact ca (fun f:C(Sd p,X)=>f t) h) h1
  . intro p q;obtain⟨b,rfl⟩:=smq (n0 j p) q;refine⟨p0.f p b,?_⟩;exact e p (p0.f p b) b (by change (SC.m _).f p b-(SC.m _).f p b∈n0 U p;rw[sS];exact Submodule.zero_mem _)
  . intro p;ext c;simp only[LinearMap.mem_range,mKr];constructor
    . rintro⟨a,rfl⟩;rw[e p (W.f p a) 0 (by simp[W];exact⟨a,rfl⟩),mz]
    . intro hc;obtain⟨b,hb⟩:=d p c;rw[e p c b hb] at hc;change mkQ (n0 j p) b=0 at hc;rw[mQa,qmk] at hc;rcases hc with ⟨z,rfl⟩
      have h4:(SC.m (⟨val,csv⟩:C(V,X))).f p
        ((SC.m (⟨val,csv⟩:C(j,V))).f p z)∈n0 U p:=by
       let fU:C(j,U):=⟨fun x=>⟨x.1.1,x.2⟩,
        (cc1 csv).subtype_mk _⟩
       refine⟨(SC.m fU).f p z,?_⟩;have p2:=ca (fun φ:QM (SC j) (SC X)=>φ.f p z) (SC.mc (⟨val,csv⟩:C(U,X)) fU);have p1:=ca (fun φ:QM (SC j) (SC X)=>φ.f p z) (SC.mc (⟨val,csv⟩:C(V,X)) (⟨val,csv⟩:C(j,V)));dsimp only[QM.comp,lca] at p2 p1;rw[<-p2,<-p1];rfl
      have u1:c.val∈n0 U p:=(by have:=Submodule.add_mem _ hb h4;simpa using this);rcases u1 with ⟨a,ha⟩;exact⟨a,se ha⟩
 let γ:QM (RC V j) (RC X U) :=
  RC.map (A:=j) (B:=U) ⟨val,csv⟩ (fun _ hv=>hv)
 have L:=RC.sE X U
 have h1:(SB.incl X U V).comp W =
   (SC.m (⟨val,csv⟩:C(U,X))).comp (QM.id (SC U)):=by
  apply QM.ext;funext p;ext a;rfl
 have h2:γ.comp Y=(RC.mk X U).comp (SB.incl X U V):=(by apply QM.ext;funext p;apply lEx;intro c;obtain⟨b,hb⟩:=d p c;simp only[QM.comp,lca];rw[e p c b hb];change mkQ (n0 U p) ((SC.m _).f p b)=mkQ (n0 U p) c.val;rw[<-sub_eq_zero,<-mB,mQa,qmk,<-neg_sub];exact Submodule.neg_mem _ hb);have w:∀k,Bijective ((SB.incl X U V).HM k):=(by intro k;have h:=m2 hU hV h6;let ρ:=cc h;have Z:=ccs h;have hl:(ρ.HM k).comp ((SB.incl X U V).HM k)=lI:=(by rw[<-QM.hc,Z.1,QM.hi]);have hr:((SB.incl X U V).HM k).comp (ρ.HM k)=lI:=(by rw[<-QM.hc,Z.2.some.hE k,QM.hi]);exact⟨Function.LeftInverse.injective (fun x=>lcf hl x),Function.RightInverse.surjective (fun y=>lcf hr y)⟩);have F:∀k,Bijective ((QM.id (SC U)).HM k):=(by intro k;rw[QM.hi];exact bijective_id)
 cases n with
 | zero =>exact a1 (W.HM 0) (Y.HM 0) (0:(RC V j).H 0→ₗ[Q0]PUnit) (0:PUnit→ₗ[Q0]PUnit) ((SC.m _).HM 0) ((RC.mk X U).HM 0) (0:(RC X U).H 0→ₗ[Q0]PUnit) (0:PUnit→ₗ[Q0]PUnit) ((QM.id (SC U)).HM 0) ((SB.incl X U V).HM 0) (γ.HM 0) (lI:PUnit→ₗ[Q0]PUnit) (lI:PUnit→ₗ[Q0]PUnit) (l.eB 0) (by rw[lRt.mpr l.s0,ker_zero]) (by rw[range_zero,ker_zero];ext x;simp) (L.eB 0) (by rw[lRt.mpr L.s0,ker_zero]) (by rw[range_zero,ker_zero];ext x;simp) (by rw[<-QM.hc,h1,QM.hc]) (by rw[<-QM.hc,h2,QM.hc]) (by ext x) (by ext x) (F 0).2 (w 0) bijective_id injective_id
 | succ m =>exact a1 (W.HM (m+1)) (Y.HM (m+1)) (l.delta m) (W.HM m) ((SC.m _).HM (m+1)) ((RC.mk X U).HM (m+1)) (L.delta m) ((SC.m _).HM m) ((QM.id (SC U)).HM (m+1)) ((SB.incl X U V).HM (m+1)) (γ.HM (m+1)) ((QM.id (SC U)).HM m) ((SB.incl X U V).HM m) (l.eB (m+1)) (l.eC m) (l.eA m) (L.eB (m+1)) (L.eC m) (L.eA m) (by rw[<-QM.hc,h1,QM.hc]) (by rw[<-QM.hc,h2,QM.hc]) (l.dN L (QM.id (SC U)) (SB.incl X U V) γ h1 h2 m) (by rw[<-QM.hc,h1,QM.hc]) (F (m+1)).2 (w (m+1)) (F m) (w m).1
end SingularSubdivision
def n3 (p:ℕ):Set (Sd p) :={t|∃i:Fin (p+1),t.val i=0}
lemma n4:n3 0=∅:=by ext t;simp only[n3,mOp,Set.mem_empty_iff_false,iff_false,not_exists];intro i;have a:=t.property.2;rw[Fin.sum_univ_one] at a;rw[Fin.eq_zero i,a];exact one_ne_zero
def n5 {X:Type}[TS X](x0:X)(H:Ht0 (cI X) (cmC X x0)) : Hq0 X PUnit.{1} where
 toFun:=cmC X PUnit.unit
 invFun:=cmC PUnit.{1} x0
 left_inv:=⟨H.symm⟩
 right_inv:=⟨ContinuousMap.Homotopy.refl _⟩
lemma SC.H_succ_subsingleton_of_contractible {X:Type} [TS X] (x0:X) (H:Ht0 (cI X) (cmC X x0))
  (n:ℕ):SS ((SC X).H (n+1)):=by
 have:=SC.hu n;exact (SC.he (n5 x0 H) (n+1)).toEquiv.subsingleton
def n6 {E:Type}[NormedAddCommGroup E][NormedSpace J E]{S:Set E}(a:Convex J S)(x0:S) : Ht0 (cI S) (cmC S x0) where
 toFun:=fun p=>⟨(1-(p.1:J))•p.2.val+(p.1:J)•x0.val,a p.2.property x0.property (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
 continuous_toFun:=by refine csm ?_ _;have b:Continuous (fun p:uI×S=>(p.1:J)) :=cc1 cf1;have c:Continuous (fun p:uI×S=>p.2.val) :=cc1 cf2;exact ((cc0.sub b).smul c).add (b.smul cc0)
 map_zero_left x:=by apply se;simp
 map_one_left x:=by apply se;simp
lemma RC.mbh {X Y:Type}[TS X][TS Y]{A:Set X}{B:Set Y}(f:C(X,Y))(c:Set.MapsTo f A B)(g:∀k,Bijective ((SC.m f).HM k))(h:∀k,Bijective ((SC.m (⟨fun x=>⟨f x.1,c x.2⟩,(f.continuous.comp csv).subtype_mk _⟩:C(A,B))).HM k))(n:ℕ) :
  Bijective ((RC.map f c).HM n):=by
 let d:C(A,B):=⟨fun x=>⟨f x.1,c x.2⟩,(f.continuous.comp csv).subtype_mk _⟩;have b:=RC.sE X A;have a:=RC.sE Y B
 have e:(SC.m f).comp (SC.m (⟨val,csv⟩:C(A,X))) =
   (SC.m (⟨val,csv⟩:C(B,Y))).comp (SC.m d):=by
  rw[<-SC.mc,<-SC.mc];rfl
 have i:(RC.map f c).comp (RC.mk X A)=(RC.mk Y B).comp (SC.m f):=(by apply QM.ext;funext p;apply lEx;intro x;rfl)
 cases n with
 | zero =>exact a1 ((SC.m _).HM 0) ((RC.mk X A).HM 0) (0:(RC X A).H 0→ₗ[Q0]PUnit) (0:PUnit→ₗ[Q0]PUnit) ((SC.m _).HM 0) ((RC.mk Y B).HM 0) (0:(RC Y B).H 0→ₗ[Q0]PUnit) (0:PUnit→ₗ[Q0]PUnit) ((SC.m d).HM 0) ((SC.m f).HM 0) ((RC.map f c).HM 0) (lI:PUnit→ₗ[Q0]PUnit) (lI:PUnit→ₗ[Q0]PUnit) (b.eB 0) (by rw[lRt.mpr b.s0,ker_zero]) (by rw[range_zero,ker_zero];ext x;simp) (a.eB 0) (by rw[lRt.mpr a.s0,ker_zero]) (by rw[range_zero,ker_zero];ext x;simp) (by rw[<-QM.hc,e,QM.hc]) (by rw[<-QM.hc,i,QM.hc]) (by ext x) (by ext x) (h 0).2 (g 0) bijective_id injective_id
 | succ m =>exact a1 ((SC.m _).HM (m+1)) ((RC.mk X A).HM (m+1)) (b.delta m) ((SC.m _).HM m) ((SC.m _).HM (m+1)) ((RC.mk Y B).HM (m+1)) (a.delta m) ((SC.m _).HM m) ((SC.m d).HM (m+1)) ((SC.m f).HM (m+1)) ((RC.map f c).HM (m+1)) ((SC.m d).HM m) ((SC.m f).HM m) (b.eB (m+1)) (b.eC m) (b.eA m) (a.eB (m+1)) (a.eC m) (a.eA m) (by rw[<-QM.hc,e,QM.hc]) (by rw[<-QM.hc,i,QM.hc]) (b.dN a (SC.m d) (SC.m f) (RC.map f c) e i m) (by rw[<-QM.hc,e,QM.hc]) (h (m+1)).2 (g (m+1)) (h m) (g m).1
lemma n7 (p:ℕ) :
  let c:Sd p:=stdSimplex.barycenter;let U:Set (Sd p):={t|t≠c};let A:Set U:={u|u.val∈n3 p}
  ∃ (r:C(U,A)) (H:Ht0 (cI U) ((⟨val,csv⟩:C(A,U)).comp r)),(∀a:A,r a.val=a)/\
   (∀ (s:uI) (a:A),H (s,a.val)=a.val):=by
 intro c U A
 by_cases hp:p=0
 . subst hp;have X:IsEmpty U:=⟨fun⟨t,ht⟩=>ht (sse t c)⟩;refine⟨⟨fun u=>(IsEmpty.false u).elim,continuous_of_discreteTopology⟩,⟨⟨fun x=>(IsEmpty.false x.2).elim,continuous_of_discreteTopology⟩,fun u=>(IsEmpty.false u).elim,fun u=>(IsEmpty.false u).elim⟩,fun a=>(IsEmpty.false a.val).elim,fun _ a=>(IsEmpty.false a.val).elim⟩
 ·
  let m:Sd p->J:=fun t =>univ.inf' Finset.univ_nonempty (fun j:Fin (p+1)=>t.val j)
  have o:Continuous m:=by
   have h:∀ (s:Fs (Fin (p+1))) (hs:s.Nonempty),
     Continuous (fun t:Sd p=>s.inf' hs (fun j=>t.val j)):=by
    intro s
    induction s using induction_on with
    | empty=>intro hs;exact (Finset.not_nonempty_empty hs).elim
    | insert a s ha ih =>
     intro _
     by_cases hs:s.Nonempty
     . have i:(fun t:Sd p=>(insert a s).inf' (Finset.insert_nonempty a s) (fun j=>t.val j)) =
         fun t:Sd p=>min (t.val a) (s.inf' hs (fun j=>t.val j)):=by
        funext t;exact Finset.inf'_insert hs _
       rw[i];exact ((continuous_apply a).comp csv).min (ih hs)
     . have y:s=∅:=not_nonempty_iff_eq_empty.mp hs
       have i:(fun t:Sd p=>(insert a s).inf' (Finset.insert_nonempty a s) (fun j=>t.val j)) =
         fun t:Sd p=>t.val a:=by
        funext t;subst y;simp
       rw[i];exact (continuous_apply a).comp csv
   exact h univ Finset.univ_nonempty
  have f:∀t j,m t<=t.val j:=fun t j =>inf'_le (fun k=>t.val k) (mu j);have d:∀t,0<=m t:=fun t=>(by rw[Finset.le_inf'_iff];intro j _;exact t.property.1 j);have b:∀t,∃j:Fin (p+1),t.val j=m t:=fun t=>(by obtain⟨j,_,F⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k:Fin (p+1)=>t.val k);exact⟨j,F.symm⟩)
  have g:∀t,m t=0<->t∈n3 p:=fun t=>by
   constructor
   . intro h0;obtain⟨j,F⟩:=b t;exact⟨j,F.trans h0⟩
   . rintro⟨j,F⟩;exact lA (F ▸ f t j) (d t)
  have e:∀t:Sd p,t≠c->(p+1:J)*m t < 1:=by
   intro t ht
   have f1:(p+1:J)*m t<=1:=by
    calc (p+1:J)*m t=∑_j:Fin (p+1),m t:=by
          rw[sCo,cUn,ccf,nsmul_eq_mul];push_cast;rfl
      _<=∑j:Fin (p+1),t.val j:=sLs fun j _=>f t j
      _=1:=t.property.2
   refine lt_of_le_of_ne f1 fun i=>ht ?_;have R:m t=((p+1:J))⁻¹:=(by have Q:(p+1:J)≠0:=(by positivity);field_simp[Q] at i ⊢;linarith)
   have Z:∀j:Fin (p+1),t.val j=m t:=by
    by_contra hne
    push Not at hne;obtain⟨w,T⟩:=hne;have G:m t < t.val w:=lt_of_le_of_ne (f t w) T.symm;have n:∑_j:Fin (p+1),m t < ∑j:Fin (p+1),t.val j :=sum_lt_sum (fun j _=>f t j) ⟨w,mu w,G⟩;rw[sCo,cUn,ccf,nsmul_eq_mul,t.property.2] at n;push_cast at n;linarith
   apply se;funext j;rw[Z j,R];simp[c,stdSimplex.barycenter]
  let Rfun:U->Sd p:=fun u =>
   ⟨fun j=>(u.val.val j-m u.val)/(1-(p+1:J)*m u.val),⟨fun j=>div_nonneg (sub_nonneg.mpr (f u.val j)) (sub_nonneg.mpr (e u.val u.property).le),
     by
      have Y:1-(p+1:J)*m u.val≠0:=sub_ne_zero.mpr (e u.val u.property).ne';rw[<-sum_div,sSd,u.val.property.2,sCo,cUn,ccf,nsmul_eq_mul];push_cast;exact div_self Y⟩⟩
  have q:Continuous Rfun:=by
   refine csm (continuous_pi fun j=>Continuous.div ?_ ?_ ?_) _
   . exact ((continuous_apply j).comp (cc1 csv)).sub (o.comp csv)
   . exact cc0.sub (cc0.mul (o.comp csv))
   . intro u;exact sub_ne_zero.mpr (e u.val u.property).ne'
  have v:∀u:U,Rfun u∈n3 p:=(by intro u;obtain⟨j,F⟩:=b u.val;refine⟨j,?_⟩;simp[Rfun,F]);have z:∀u:U,Rfun u≠c:=(by intro u i;obtain⟨j,F⟩:=v u;rw[i] at F;have Q:(0:J) < ((p+1:J))⁻¹:=(by positivity);simp[c,stdSimplex.barycenter] at F;linarith);have L:∀u:U,u.val∈n3 p->Rfun u=u.val:=(by intro u hu;have f0:=(g u.val).mpr hu;apply se;funext j;simp[Rfun,f0])
  let r:C(U,A) :=
   ⟨fun u=>⟨⟨Rfun u,z u⟩,v u⟩,(q.subtype_mk _).subtype_mk _⟩
  have V:∀ (s:uI) (u:U),(⟨fun j=>(1-(s:J))*u.val.val j+(s:J)*(Rfun u).val j,⟨fun j=>add_nonneg (mNn (sub_nonneg.mpr s.property.2) (u.val.property.1 j)) (mNn s.property.1 ((Rfun u).property.1 j)),
      by
       rw[sAd,<-mul_sum,<-mul_sum,
         u.val.property.2,(Rfun u).property.2];ring⟩⟩:Sd p)≠c:=by
   intro s u i;obtain⟨j,F⟩:=b u.val;have W:0 < 1-(p+1:J)*m u.val:=sub_pos.mpr (e u.val u.property);have f2:(Rfun u).val j=0:=(by simp[Rfun,F]);have P:=ca (fun t:Sd p=>t.val j) i;simp only[f2,mZ,az,c,stdSimplex.barycenter,ccf] at P;have h1:(1-(s:J))*m u.val<=m u.val :=mul_le_of_le_one_left (d u.val) (by linarith [s.property.1]);have h2:(p+1:J)*((1-(s:J))*m u.val)=1:=(by rw[<-F,P];push_cast;have c0:(p+1:J)≠0:=(by positivity);field_simp[c0]);have h3:(p+1:J)*((1-(s:J))*m u.val)<=(p+1:J)*m u.val :=mll h1 (by positivity);linarith [e u.val u.property]
  refine⟨r,
   { toFun:=fun l =>
      ⟨⟨fun j=>(1-(l.1:J))*l.2.val.val j+(l.1:J)*(Rfun l.2).val j,⟨fun j=>add_nonneg (mNn (sub_nonneg.mpr l.1.property.2) (l.2.val.property.1 j)) (mNn l.1.property.1 ((Rfun l.2).property.1 j)),
        by
         rw[sAd,<-mul_sum,<-mul_sum,l.2.val.property.2,(Rfun l.2).property.2];ring⟩⟩,
       V l.1 l.2⟩
     continuous_toFun:=by refine csm (csm (continuous_pi fun j=>?_) _) _;have hs:Continuous (fun l:uI×U=>(l.1:J)) :=cc1 cf1;have hu:Continuous (fun l:uI×U=>l.2.val.val j) :=(continuous_apply j).comp (cc1 (cc1 cf2));have hR:Continuous (fun l:uI×U=>(Rfun l.2).val j) :=(continuous_apply j).comp (cc1 (q.comp cf2));exact ((cc0.sub hs).mul hu).add (hs.mul hR)
     map_zero_left:=fun u=>by apply se;apply se;funext j;simp
     map_one_left:=fun u=>by apply se;apply se;funext j;simp[r] },
   fun a=>by apply se;apply se;exact L a.val a.property,
   fun s a=>by
    apply se;apply se;funext j;change (1-(s:J))*a.val.val.val j+(s:J)*(Rfun a.val).val j=a.val.val.val j;rw[L a.val a.property];ring⟩
lemma RC.map_comp {X Y Z:Type}[TS X][TS Y][TS Z]{A:Set X}{B:Set Y}{C:Set Z}(g:C(Y,Z))(a:Set.MapsTo g B C)(f:C(X,Y))(b:Set.MapsTo f A B) :
  RC.map (g.comp f) (a.comp b)=(RC.map g a).comp (RC.map f b):=by
 apply QM.ext;funext p;apply lEx;intro q;obtain⟨x,rfl⟩:=smq (n0 A p) q;change mkQ (n0 C p) ((SC.m (g.comp f)).f p x) =mkQ (n0 C p) ((SC.m g).f p ((SC.m f).f p x));rw[SC.mc];rfl
lemma n8 {X:Type}[TS X][T2Space X](p:ℕ)(L:Set X)(T:IsClosed L)(f:C(Sd p,X))(l:Function.Injective f)(G:f '' n3 p=sRg f∩L)(y0:sRg f∪L=Set.univ)(k:ℕ) : Bijective
   ((RC.map f (fun t ht=>((G ▸ Set.mem_image_of_mem f ht):f t∈sRg f∩L).2)).HM k):=by
 have F:Set.MapsTo f (n3 p) L:=fun t ht =>((G ▸ Set.mem_image_of_mem f ht):f t∈sRg f∩L).2;have y2:CompactSpace (Sd p):=(by change CompactSpace (stdSimplex J (Fin (p+1)));exact ick.mp (isCompact_stdSimplex J (Fin (p+1))));have h3:Topology.IsClosedEmbedding f:=f.continuous.isClosedEmbedding l;have Q:IsClosed (sRg f):=h3.isClosed_range;let f1:Sd p≃sRg f:=Equiv.ofInjective f l
 let eF:Sd p≃ₜsRg f :=
  { toEquiv:=f1
    continuous_toFun:=f.continuous.subtype_mk _
    continuous_invFun:=h3.isEmbedding.continuous_iff.mpr (by
     have z:f∘f1.invFun=val:=(by funext x;exact ca val (f1.apply_symm_apply x));rw[z];exact csv) }
 have y1:∀t,(eF t).val=f t:=fun _=>rfl;have b:∀x:sRg f,f (eF.symm x)=x.val:=fun x =>ca val (eF.apply_symm_apply x);let Y:Sd p:=stdSimplex.barycenter;let bX:X:=f Y;let Up:Set (Sd p):={t|t≠Y};let Vp:Set (Sd p):=(n3 p)ᶜ;let UX:Set X:={x|x≠bX};let VX:Set X:=Lᶜ;have Z:IsClosed (n3 p):=(by have:n3 p=⋃j:Fin (p+1),{t:Sd p|t.val j=0}:=(by ext t;simp[n3]);rw[this];exact isClosed_iUnion_of_finite fun j =>isClosed_eq ((continuous_apply j).comp csv) cc0);have i1:iO Up:=isOpen_ne;have h7:iO Vp:=Z.isOpen_compl;have i:Y∉n3 p:=(by rintro⟨j,hj⟩;simp[Y,stdSimplex.barycenter] at hj;have:(0:J) < (p+1:J)⁻¹:=(by positivity);linarith)
 have r2:Up∪Vp=Set.univ:=by
  ext t;simp only[mUn,smu,iff_true,Up,Vp,mOp,mCp]
  by_cases h:t=Y
  . right;rw[h];exact i
  . left;exact h
 have i2:iO UX:=isOpen_ne;have i0:iO VX:=T.isOpen_compl;have R:bX∉L:=(by intro z6;have h2:bX∈f '' n3 p:=(by rw[G];exact⟨mem_range_self Y,z6⟩);rcases h2 with ⟨t,ht,y5⟩;exact i (l y5 ▸ ht))
 have t0:UX∪VX=Set.univ:=by
  ext x;simp only[mUn,smu,iff_true,UX,VX,mOp,mCp]
  by_cases h:x=bX
  . right;rw[h];exact R
  . left;exact h
 have w:Set.MapsTo (cI (Sd p)) (n3 p) Up :=fun t ht z=>i (z ▸ ht);have V:Set.MapsTo (cI X) L UX :=fun x hx z=>R (z ▸ hx);have W:Set.MapsTo f Up UX:=fun t ht z=>ht (l z);obtain⟨rp,Hp,r0,p1⟩:=n7 p
 have v0:Bijective ((RC.map (cI (Sd p)) w).HM k):=by
  apply RC.mbh
  . intro m;rw[SC.mi,QM.hi];exact bijective_id
  . intro m
    let eA:Homeomorph (n3 p) {u:Up|u.val∈n3 p} :=
     { toFun:=fun t=>⟨⟨t.val,w t.property⟩,t.property⟩
       invFun:=fun u=>⟨u.val.val,u.property⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl
       continuous_toFun:=(cs1 _).subtype_mk _
       continuous_invFun:=(cc1 csv).subtype_mk _ }
    let z:Hq0 (n3 p) Up :=
     { toFun:=⟨fun t=>⟨t.val,w t.property⟩,cs1 _⟩
       invFun:=(⟨eA.symm,eA.symm.continuous⟩:C({u:Up|u.val∈n3 p},n3 p)).comp rp
       left_inv:=⟨ContinuousMap.Homotopy.refl _ |> fun h=>by
        convert h;apply ContinuousMap.ext;intro t;apply se
        exact (ca (fun a=>a.val.val) (r0 (eA t))).symm⟩
       right_inv:=⟨Hp.symm⟩ }
    exact (SC.he z m).bijective
 have u1:Bijective ((RC.map (cI X) V).HM k):=by
  apply RC.mbh
  . intro m;rw[SC.mi,QM.hi];exact bijective_id
  . intro m;let FU:Set UX:={u|u.val∈sRg f};let LU:Set UX:={u|u.val∈L};have h0:IsClosed FU:=Q.preimage csv;have f2:IsClosed LU:=T.preimage csv;have P:FU∪LU=Set.univ:=(by ext u;simp only[mUn,smu,iff_true,FU,LU,mOp];have:=y0 ▸ smu u.val;exact this);have d:∀ (u:UX) (hu:u∈FU),eF.symm ⟨u.val,hu⟩≠Y:=(by intro u hu z;apply u.property;have:=ca f z;rw[b] at this;exact this)
    let e:uI×UX->UX:=fun su =>
     if hu:su.2∈FU then
      let t':=Hp (su.1,⟨eF.symm ⟨su.2.val,hu⟩,d su.2 hu⟩)
      ⟨f t'.val,W t'.property⟩
     else su.2
    have U:∀ (s:uI) (u:UX),u∈LU->e (s,u)=u:=by
     intro s u z0;dsimp only[e]
     split_ifs with n
     . have h2:u.val∈f '' n3 p:=(by rw[G];exact⟨n,z0⟩);rcases h2 with ⟨t,ht,y5⟩;have z1:eF.symm ⟨u.val,n⟩=t:=l (by rw[b,y5]);have y6:(⟨eF.symm ⟨u.val,n⟩,d u n⟩:Up).val∈n3 p:=z1 ▸ ht;have y9:=p1 s ⟨⟨eF.symm ⟨u.val,n⟩,d u n⟩,y6⟩;apply se;change f (Hp (s,⟨eF.symm ⟨u.val,n⟩,d u n⟩)).val=u.val;rw[y9];exact b ⟨u.val,n⟩
     . rfl
    have c0:Continuous e:=by
     rw[<-continuousOn_univ]
     have y3:(Set.univ:Set (uI×UX)) =
       ((Set.univ:Set uI)×ˢFU)∪((Set.univ:Set uI)×ˢLU):=by
      ext ⟨s,u⟩;simp only[smu,mUn,Set.mem_prod,true_and,true_iff];have:=P ▸ smu u;exact this
     rw[y3];apply ContinuousOn.union_of_isClosed
     ·
      have h1:Continuous (fun p:(Set.univ:Set uI)×ˢFU =>
        (⟨f (Hp (p.val.1,⟨eF.symm ⟨p.val.2.val,p.property.2⟩,d p.val.2 p.property.2⟩)).val,W (Hp (p.val.1,⟨eF.symm ⟨p.val.2.val,p.property.2⟩,
          d p.val.2 p.property.2⟩)).property⟩:UX)):=by
       refine csm (f.continuous.comp (cc1 (Hp.continuous.comp ?_))) _;refine Continuous.prodMk (cf1.comp csv) ?_;refine csm (eF.symm.continuous.comp ?_) _;exact (cc1 (cf2.comp csv)).subtype_mk _
      rw[continuousOn_iff_continuous_domRestrict];refine h1.congr fun p=>?_;change _=e p.val;simp only[e,dif_pos p.property.2]
     ·
      rw[continuousOn_iff_continuous_restrict];refine (cf2.comp csv).congr fun p=>?_;exact (U p.val.1 p.val.2 p.property.2).symm
     . exact isClosed_univ.prod h0
     . exact isClosed_univ.prod f2
    have f0:∀u:UX,(e (1,u)).val∈L:=by
     intro u;dsimp only[e]
     split_ifs with n
     . change f (Hp (1,⟨eF.symm ⟨u.val,n⟩,d u n⟩)).val∈L;rw[Hp.apply_one];exact F (rp ⟨eF.symm ⟨u.val,n⟩,d u n⟩).property
     . have:=P ▸ smu u;exact this.resolve_left n
    let rX:C(UX,L) :=
     ⟨fun u=>⟨(e (1,u)).val,f0 u⟩,(cc1 (c0.comp (cc0.prodMk cid))).subtype_mk _⟩
    let iL:C(L,UX):=⟨fun x=>⟨x.val,V x.property⟩,cs1 _⟩
    let HX:Ht0 (cI UX) (iL.comp rX) :=
     { toFun:=e
       continuous_toFun:=c0
       map_zero_left:=fun u=>by
        dsimp only[e]
        split_ifs with n
        . apply se;change f (Hp (0,⟨eF.symm ⟨u.val,n⟩,d u n⟩)).val=u.val;rw[Hp.apply_zero];exact b ⟨u.val,n⟩
        . rfl
       map_one_left:=fun u=>by apply se;rfl }
    let z:Hq0 L UX :=
     { toFun:=iL
       invFun:=rX
       left_inv:=⟨ContinuousMap.Homotopy.refl _ |> fun h=>by
        convert h;apply ContinuousMap.ext;intro x;apply se
        exact (ca val (U 1 (iL x) x.property)).symm⟩
       right_inv:=⟨HX.symm⟩ }
    exact (SC.he z m).bijective
 have h6:∀t:Vp,f t.val∈VX:=fun t z2 =>t.property (by have h2:f t.val∈f '' n3 p:=(by rw[G];exact⟨mem_range_self t.val,z2⟩);rcases h2 with ⟨s,hs,z4⟩;exact l z4 ▸ hs);have o:∀x:VX,x.val∈sRg f:=fun x =>(y0 ▸ smu x.val).resolve_right x.property;let fV:C(Vp,VX):=⟨fun t=>⟨f t.val,h6 t⟩,(f.continuous.comp csv).subtype_mk _⟩
 let gV:C(VX,Vp) :=
  ⟨fun x=>⟨eF.symm ⟨x.val,o x⟩,fun y6 =>
   x.property (by
    have:=F y6
    rwa[b] at this)⟩,
   (eF.symm.continuous.comp (cs1 _)).subtype_mk _⟩
 have g:Set.MapsTo fV {v:Vp|v.val∈Up} {v:VX|v.val∈UX} :=fun v hv=>W hv;have r:Set.MapsTo gV {v:VX|v.val∈UX} {v:Vp|v.val∈Up}:=(by intro x hx z;apply hx;have h1:=ca f z;dsimp only[gV,ContinuousMap.coe_mk] at h1;rw[b] at h1;exact h1);have u0:Bijective ((RC.map fV g).HM k):=(by have z3:gV.comp fV=cI Vp:=(by apply ContinuousMap.ext;intro t;apply se;exact l (b ⟨f t.val,mem_range_self t.val⟩));have z5:fV.comp gV=cI VX:=(by apply ContinuousMap.ext;intro x;apply se;exact b ⟨x.val,o x⟩);have hl:((RC.map gV r).HM k).comp ((RC.map fV g).HM k)=lI:=(by rw[<-QM.hc,<-RC.map_comp];have y4:RC.map (gV.comp fV) (r.comp g)=QM.id _:=(by apply QM.ext;funext q;apply lEx;intro c;obtain⟨y,rfl⟩:=smq _ c;change mkQ _ ((SC.m (gV.comp fV)).f q y)=mkQ _ y;rw[z3,SC.mi];rfl);rw[y4,QM.hi]);have hr:((RC.map fV g).HM k).comp ((RC.map gV r).HM k)=lI:=(by rw[<-QM.hc,<-RC.map_comp];have y4:RC.map (fV.comp gV) (g.comp r)=QM.id _:=(by apply QM.ext;funext q;apply lEx;intro c;obtain⟨y,rfl⟩:=smq _ c;change mkQ _ ((SC.m (fV.comp gV)).f q y)=mkQ _ y;rw[z5,SC.mi];rfl);rw[y4,QM.hi]);exact⟨Function.LeftInverse.injective (fun x=>lcf hl x),Function.RightInverse.surjective (fun y=>lcf hr y)⟩);have h4:=n2 i1 h7 r2 k;have r1:=n2 i2 i0 t0 k
 have y8:((RC.map f W).HM k).comp ((RC.map (A:={v:Vp|v.val∈Up}) (B:=Up) ⟨val,csv⟩ (fun _ hv=>hv)).HM k) =((RC.map (A:={v:VX|v.val∈UX}) (B:=UX) ⟨val,csv⟩ (fun _ hv=>hv)).HM k).comp
   ((RC.map fV g).HM k):=by
  rw[<-QM.hc,<-QM.hc];congr 1;apply QM.ext;funext q;apply lEx;intro c;obtain⟨y,rfl⟩:=smq _ c;change mkQ (n0 UX q) ((SC.m f).f q ((SC.m ⟨val,csv⟩).f q y)) =mkQ (n0 UX q) ((SC.m ⟨val,csv⟩).f q ((SC.m fV).f q y));rw[<-lca,<-lca]
  have h1:((SC.m f).comp (SC.m (⟨val,csv⟩:C(Vp,Sd p)))) =
    ((SC.m (⟨val,csv⟩:C(VX,X))).comp (SC.m fV)):=by
   rw[<-SC.mc,<-SC.mc];rfl
  exact ca (mkQ (n0 UX q)) (ca (fun φ:QM (SC Vp) (SC X)=>φ.f q y) h1)
 have p0:Bijective ((RC.map f W).HM k):=by
  have p2:Bijective (((RC.map f W).HM k).comp
    ((RC.map (A:={v:Vp|v.val∈Up}) (B:=Up) ⟨val,csv⟩ (fun _ hv=>hv)).HM k)):=by
   rw[y8];exact r1.comp u0
  refine⟨fun x9 w0 hx=>?_,fun y=>?_⟩
  . obtain⟨z8,rfl⟩:=h4.2 x9;obtain⟨z7,rfl⟩:=h4.2 w0;exact ca _ (p2.1 hx)
  . obtain⟨u,hu⟩:=p2.2 y;exact⟨_,hu⟩
 have y7:((RC.map (cI X) V).HM k).comp ((RC.map f F).HM k) =
   ((RC.map f W).HM k).comp ((RC.map (cI (Sd p)) w).HM k):=by
  rw[<-QM.hc,<-QM.hc,<-RC.map_comp,<-RC.map_comp];congr 1
 have h5:Bijective (((RC.map (cI X) V).HM k).comp ((RC.map f F).HM k)):=(by rw[y7];exact p0.comp v0)
 exact⟨fun x9 w0 hx=>h5.1 (by simp only[lca,hx]),
    fun y=>by
     obtain⟨x,hx⟩:=h5.2 (((RC.map (cI X) V).HM k) y);exact⟨x,u1.1 hx⟩⟩
lemma n9 {v:Type}[TS v](B:Set v)(q:Set B)(p:B)(j:p∈q)(o:Ht0 (cI v) (cmC v p.1))(n:Ht0 (cI q) (cmC q ⟨p,j⟩))(f:∀k,SS ((SC v).H (k+1)))(h:∀k,SS ((SC q).H (k+1))) :
  ∀k:ℕ,Bijective (((RC.mk B q).HM k).comp ((RC.sE v B).delta k)):=by
 have a:=RC.sE v B;have c:=RC.sE B q;intro k;let i:C(B,v):=⟨val,csv⟩;let g:C(q,B):=⟨val,csv⟩
 let z:Hq0 q v :=
  { toFun:=i.comp g
    invFun:=cmC v ⟨p,j⟩
    left_inv:=⟨n.symm⟩
    right_inv:=⟨o.symm⟩ }
 have e:∀m,Bijective (((SC.m i).HM m).comp ((SC.m g).HM m)):=(by intro m;rw[<-QM.hc,<-SC.mc];exact (SC.he z m).bijective)
 cases k with
 | zero =>
  constructor
  . rw[injective_iff_map_eq_zero];intro x F;simp only[lca] at F;have d:a.delta 0 x∈range ((SC.m g).HM 0):=(by rw[c.eB 0];exact F);rcases d with ⟨u,hu⟩;have P:((SC.m i).HM 0) (((SC.m g).HM 0) u)=0:=(by rw[hu];have:a.delta 0 x∈ker ((SC.m i).HM 0):=(by rw[<-a.eA 0];exact⟨x,rfl⟩);exact this);have L:u=0:=(e 0).1 (by rw[lca,P,mz]);rw[L,mz] at hu;have t:x∈ker (a.delta 0):=hu.symm;rw[<-a.eC 0] at t;rcases t with ⟨w,rfl⟩
    haveI:=f 0
    rw[sse w 0,mz]
  . intro y;obtain⟨b,rfl⟩:=c.s0 y;obtain⟨u,hu⟩:=(e 0).2 ((SC.m i).HM 0 b);have l:b-((SC.m g).HM 0) u∈ker ((SC.m i).HM 0):=(by rw[mKr,mB];simp only[lca] at hu;rw[hu,sS]);rw[<-a.eA 0] at l;rcases l with ⟨x,F⟩;refine⟨x,?_⟩;simp only[lca,F,mB];have P:((RC.mk B q).HM 0) (((SC.m g).HM 0) u)=0:=(by have:((SC.m g).HM 0) u∈ker ((RC.mk B q).HM 0):=(by rw[<-c.eB 0];exact⟨u,rfl⟩);exact this);rw[P,sZ]
 | succ m =>
  have r:Bijective (a.delta (m+1)):=by
   haveI:=f m
   haveI:=f (m+1)
   constructor
   . rw[injective_iff_map_eq_zero];intro x F;have d:x∈ker (a.delta (m+1)):=F;rw[<-a.eC (m+1)] at d;rcases d with ⟨w,rfl⟩;rw[sse w 0,mz]
   . intro b;have d:b∈ker ((SC.m i).HM (m+1)):=sse _ _;rw[<-a.eA (m+1)] at d;exact d
  have s:Bijective ((RC.mk B q).HM (m+1)):=by
   haveI:=h m
   constructor
   . rw[injective_iff_map_eq_zero];intro b R;have d:b∈ker ((RC.mk B q).HM (m+1)):=R;rw[<-c.eB (m+1)] at d;rcases d with ⟨u,rfl⟩;rw[sse u 0,mz]
   . intro y
     have G:c.delta m y=0:=by
      cases m with
      | zero =>have l:c.delta 0 y∈ker ((SC.m g).HM 0):=(by rw[<-c.eA 0];exact⟨y,rfl⟩);rw[mKr] at l;exact (e 0).1 (by simp only[lca,l,mz])
      | succ Q =>
       haveI:=h Q
       exact sse _ _
     have d:y∈ker (c.delta m):=G;rw[<-c.eC m] at d;exact d
  exact s.comp r
lemma o0 (p:ℕ) : (∀i≠p,SS ((RC (Sd p) (n3 p)).H i))/\∃e:(RC (Sd p) (n3 p)).H p≃ₗ[Q0]Q0,e ((RC (Sd p) (n3 p)).kH p ⟨(RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1),
     by
      cases p with
      | zero=>trivial
      | succ m =>
       change mkQ (n0 (n3 (m+1)) m) (b0 (Sd (m+1)) m (single (cI (Sd (m+1))) 1))=0;rw[b1,mS];apply sum_eq_zero;intro i _;rw[ms,mQa]
       have h0:Submodule.Quotient.mk (p:=n0 (n3 (m+1)) m)
         (single ((cI (Sd (m+1))).comp (a4 i)) 1)=0:=by
        rw[qmk]
        let fBi:C(Sd m,n3 (m+1)) :=
         ⟨fun t=>⟨a4 i t,⟨i,a7 i t⟩⟩,(a4 i).continuous.subtype_mk _⟩
        exact⟨single fBi 1,by rw[SC.ms0];rfl⟩
       rw[h0,smul_zero]⟩)=1:=by
 induction p with
 | zero =>
  have v0:∀q,n0 (n3 0) q=⊥:=(by intro q;rw[n4,Submodule.eq_bot_iff];rintro _ ⟨a,rfl⟩;have y5:IsEmpty (C(Sd q,(∅:Set (Sd 0)))) :=⟨fun σ=>(σ (Classical.arbitrary _)).property⟩;have:SS (a9 (∅:Set (Sd 0)) q):=uniqueOfLeft.instSubsingleton;rw[sse a 0,mz])
  have w:∀q,Bijective ((RC.mk (Sd 0) (n3 0)).HM q):=by
   intro q;have i0:=RC.sE (Sd 0) (n3 0);have h0:∀k,SS ((SC (n3 0)).H k):=fun k=>(by have:IsEmpty (n3 0):=⟨fun x=>by rw[n4] at x;exact x.2⟩;exact SC.hm k);constructor
   . rw[injective_iff_map_eq_zero];intro x hx;have f2:x∈range ((SC.m (⟨val,csv⟩:C(n3 0,Sd 0))).HM q):=(by rw[i0.eB q];exact hx);rcases f2 with ⟨y,rfl⟩;have:=h0 q;rw[sse y 0,mz]
   . cases q with
     | zero=>exact i0.s0
     | succ m =>intro y;have:=h0 m;have f2:y∈ker (i0.delta m):=sse _ _;rw[<-i0.eC m] at f2;exact f2
  have p2:SS (Sd 0):=⟨fun a b=>by
   apply se;funext i;have ha:=a.property.2;have hb:=b.property.2;rw[Fin.sum_univ_one] at ha hb;rw[Fin.eq_zero i,ha,hb]⟩
  let e0:Hq0 (Sd 0) PUnit.{1} :=
   { toFun:=cmC _ PUnit.unit
     invFun:=cmC _ (Classical.arbitrary (Sd 0))
     left_inv:=⟨ContinuousMap.Homotopy.refl _ |> fun h=>by
      convert h;apply ContinuousMap.ext;intro t;exact sse _ _⟩
     right_inv:=⟨ContinuousMap.Homotopy.refl _⟩ }
  let d:∀q,(SC (Sd 0)).H q≃ₗ[Q0](SC PUnit.{1}).H q :=
   SC.he e0
  constructor
  . intro i hi
    cases i with
    | zero=>exact (hi rfl).elim
    | succ m =>
     have:=SC.hu m;have:SS ((SC (Sd 0)).H (m+1)) :=(d (m+1)).toEquiv.subsingleton;exact (leB _ (w (m+1))).symm.toEquiv.subsingleton
  . let y3:(RC (Sd 0) (n3 0)).H 0≃ₗ[Q0]Q0 :=
     (leB _ (w 0)).symm.trans ((d 0).trans SC.hz)
    refine⟨y3,?_⟩
    let p0:(SC (Sd 0)).cy 0 :=
     ⟨single (cI (Sd 0)) 1,mem_top⟩
    have y0:(RC (Sd 0) (n3 0)).kH 0 ⟨(RC.mk (Sd 0) (n3 0)).f 0 (single (cI (Sd 0)) 1),_⟩ =(leB _ (w 0)) ((SC (Sd 0)).kH 0 p0):=rfl;change SC.hz ((d 0) ((leB _ (w 0)).symm _))=1;rw[y0,LinearEquiv.symm_apply_apply]
    have r2:(d 0) ((SC (Sd 0)).kH 0 p0) =
      (SC PUnit.{1}).kH 0 ⟨single (cmC (Sd 0) PUnit.unit) 1,mem_top⟩:=by
     dsimp only[d,SC.he];change (SC PUnit.{1}).kH 0 _=_;congr 1;apply se;change (SC.m e0.toFun).f 0 (single (cI (Sd 0)) 1)=_;rw[SC.ms0];congr 1
    rw[r2];change (single (cmC (Sd 0) PUnit.unit) (1:Q0)) (cmC (Sd 0) PUnit.unit)=1;simp
 | succ p ih =>
  let F:=Sd (p+1);let B:=n3 (p+1);let n:Set B:={x|∃j:Fin (p+1),x.val.val j.succ=0};let p1:Set B:={x|x.val.val 0=0};let bF:B:=⟨a4 0 stdSimplex.barycenter,⟨0,a7 0 _⟩⟩;have r:Ht0 (cI F) (cmC F (stdSimplex.vertex 0)) :=n6 (convex_stdSimplex J (Fin (p+2))) (stdSimplex.vertex 0);let o:B:=⟨stdSimplex.vertex 0,⟨Fin.last (p+1),by simp⟩⟩;have s:o∈n:=⟨0,by simp[o]⟩
  have G:Ht0 (cI n)
    (cmC n ⟨o,s⟩):=by
   refine
    { toFun:=fun sx =>
       ⟨⟨⟨(1-(sx.1:J))•sx.2.val.val.val+(sx.1:J)•o.val.val,convex_stdSimplex J (Fin (p+2)) sx.2.val.val.property o.val.property (sub_nonneg.mpr sx.1.property.2) sx.1.property.1 (by ring)⟩,
        by
         obtain⟨j,hj⟩:=sx.2.property;refine⟨j.succ,?_⟩
         simp[hj,o]⟩,
        by
         obtain⟨j,hj⟩:=sx.2.property;refine⟨j,?_⟩;simp[hj,o]⟩
      continuous_toFun:=by refine csm (csm (csm ?_ _) _) _;have hs:Continuous (fun sx:uI×n=>(sx.1:J)) :=cc1 cf1;have hx:Continuous (fun sx:uI×n=>sx.2.val.val.val) :=cc1 (cc1 (cc1 cf2));exact ((cc0.sub hs).smul hx).add (hs.smul cc0)
      map_zero_left:=fun x=>by apply se;apply se;apply se;simp
      map_one_left:=fun x=>by apply se;apply se;apply se;simp }
  have Y:∀k,SS ((SC F).H (k+1)) :=SC.H_succ_subsingleton_of_contractible (stdSimplex.vertex 0) r;have X:∀k,SS ((SC n).H (k+1)) :=SC.H_succ_subsingleton_of_contractible ⟨o,s⟩ G;have g:=RC.sE F B;have y4:=RC.sE B n
  have h5:SS ((RC F B).H 0):=by
   have r1:Surjective ((SC.m (⟨val,csv⟩:C(B,F))).HM 0):=by
    let f1:C(n,F):=⟨fun x=>x.1.1,cc1 csv⟩;let Q:C(F,n):=cmC F ⟨o,s⟩;have V:Ht0 (f1.comp Q) (cI F):=r.symm;intro y;refine⟨(SC.m (⟨val,csv⟩:C(n,B))).HM 0 ((SC.m Q).HM 0 y),?_⟩
    have t0:((SC.m (⟨val,csv⟩:C(B,F))).HM 0) (((SC.m (⟨val,csv⟩:C(n,B))).HM 0) ((SC.m Q).HM 0 y)) =
      ((SC.m (f1.comp Q)).HM 0) y:=by
     rw[SC.mc,QM.hc,lca];have h1:f1=(⟨val,csv⟩:C(B,F)).comp (⟨val,csv⟩:C(n,B)):=rfl;rw[h1,SC.mc,QM.hc,lca]
    rw[t0,SC.hH V 0,SC.mi,QM.hi,lia]
   refine⟨fun x y=>?_⟩;obtain⟨u,rfl⟩:=g.s0 x;obtain⟨v,rfl⟩:=g.s0 y;obtain⟨a,ha⟩:=r1 (u-v);have i2:u-v∈ker ((RC.mk F B).HM 0):=(by rw[<-g.eB 0];exact⟨a,ha⟩);rw[mKr,mB] at i2;exact sub_eq_zero.mp i2
  have L:∀k:ℕ,Bijective (((RC.mk B n).HM k).comp (g.delta k)) :=n9 B n o s r G Y X
  let z:C(Sd p,B) :=
   ⟨fun t=>⟨a4 0 t,⟨0,a7 0 t⟩⟩,(a4 0).continuous.subtype_mk _⟩
  have f:Set.MapsTo z (n3 p) n:=(by rintro t ⟨j,hj⟩;refine⟨j,?_⟩;change (a4 0 t).val j.succ=0;simpa[Fin.succAbove_zero] using (a6 0 t j).trans hj);have h3:Function.Injective z:=(by intro y8 y7 h;apply se;funext j;have h1:=ca (fun x:B=>x.val.val j.succ) h;simp only[z,ContinuousMap.coe_mk] at h1;have hs:j.succ=(0:Fin (p+2)).succAbove j:=(by simp[Fin.succAbove_zero]);rw[hs,a6,a6] at h1;exact h1)
  have T:sRg z=p1:=by
   ext x;constructor
   . rintro⟨t,rfl⟩;exact a7 0 t
   . intro hx
     refine⟨⟨fun j=>x.val.val j.succ,⟨fun j=>x.val.property.1 j.succ,by
       have i1:=x.val.property.2;rw[Fin.sum_univ_succ,hx,zA] at i1;exact i1⟩⟩,?_⟩
     apply se;apply se;funext i
     cases i using cases with
     | zero=>exact (a7 0 _).trans hx.symm
     | succ j =>change (a4 0 _).val ((0:Fin (p+2)).succAbove j)=_;rw[a6]
  have R:IsClosed n:=(by have:n=⋃j:Fin (p+1),{x:B|x.val.val j.succ=0}:=(by ext x;simp[n]);rw[this];exact isClosed_iUnion_of_finite fun j =>isClosed_eq ((continuous_apply j.succ).comp (cc1 csv)) cc0)
  have U:z '' n3 p=sRg z∩n:=by
   ext x;constructor
   . rintro⟨t,ht,rfl⟩;exact⟨mem_range_self t,f ht⟩
   . rintro⟨⟨t,rfl⟩,⟨j,hj⟩⟩;refine⟨t,⟨j,?_⟩,rfl⟩;have hs:j.succ=(0:Fin (p+2)).succAbove j:=(by simp[Fin.succAbove_zero]);change (a4 0 t).val j.succ=0 at hj;rwa[hs,a6] at hj
  have h4:sRg z∪n=Set.univ:=by
   rw[T];ext x;simp only[mUn,smu,iff_true,p1,n,mOp];obtain⟨i,hi⟩:=x.property
   cases i using cases with
   | zero=>left;exact hi
   | succ j=>right;exact⟨j,hi⟩
  have l:∀k,Bijective ((RC.map z f).HM k) :=n8 p n R z h3 U h4;rcases ih with ⟨W,u1,x9⟩;constructor
  . intro i hi
    cases i with
    | zero=>exact h5
    | succ k =>have y6:k≠p:=fun h=>hi (ca Nat.succ h);have h1:SS ((RC (Sd p) (n3 p)).H k):=W k y6;have h2:SS ((RC B n).H k) :=(leB _ (l k)).symm.toEquiv.subsingleton;exact (leB _ (L k)).toEquiv.subsingleton
  . let h7:(RC F B).H (p+1)≃ₗ[Q0]Q0 :=
     (leB _ (L p)).trans ((leB _ (l p)).symm.trans u1)
    refine⟨h7,?_⟩;let fBi:Fin (p+2)->C(Sd p,B):=fun i =>⟨fun t=>⟨a4 i t,⟨i,a7 i t⟩⟩,(a4 i).continuous.subtype_mk _⟩;let c:a9 B p:=∑i:Fin (p+2),(-1:Q0)^i.val•single (fBi i) 1
    have f0:(SC.m (⟨val,csv⟩:C(B,F))).f p c =
      b0 F p (single (cI F) 1):=by
     dsimp only[c];rw[mS,b1];apply fsc0;intro i _;rw[ms,SC.ms0];rfl
    have P:c∈(SC B).cy p:=g.dY p _ c f0
    let u0:(RC F B).cy (p+1) :=
     ⟨(RC.mk F B).f (p+1) (single (cI F) 1),by
      change mkQ (n0 B p) (b0 F p (single (cI F) 1))=0;rw[mQa,qmk];exact⟨c,f0⟩⟩
    have Z:g.delta p ((RC F B).kH (p+1) u0) =(SC B).kH p ⟨c,P⟩ :=g.dM p u0 (single (cI F) 1) rfl c f0 P
    have w0:(RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1) ∈
      (RC (Sd p) (n3 p)).cy p:=by
     cases p with
     | zero=>exact mem_top
     | succ m =>
      change mkQ (n0 (n3 (m+1)) m) (b0 (Sd (m+1)) m (single (cI (Sd (m+1))) 1))=0;rw[b1,mS];apply sum_eq_zero;intro i _;rw[ms,mQa]
      have h0:Submodule.Quotient.mk (p:=n0 (n3 (m+1)) m)
        (single ((cI (Sd (m+1))).comp (a4 i)) 1)=0:=by
       rw[qmk]
       let y2:C(Sd m,n3 (m+1)) :=
        ⟨fun t=>⟨a4 i t,⟨i,a7 i t⟩⟩,(a4 i).continuous.subtype_mk _⟩
       exact⟨single y2 1,by rw[SC.ms0];rfl⟩
      rw[h0,smul_zero]
    have h6:((RC.mk B n).HM p) ((SC B).kH p ⟨c,P⟩) =(RC.map z f).HM p ((RC (Sd p) (n3 p)).kH p
       ⟨(RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1),w0⟩):=by
     have c0:(RC.mk B n).f p c =(RC.map z f).f p ((RC.mk (Sd p) (n3 p)).f p
        (single (cI (Sd p)) 1)):=by
      dsimp only[c];rw[mS,Fin.sum_univ_succ]
      have r0:∑j:Fin (p+1),
        (RC.mk B n).f p ((-1:Q0)^j.succ.val•single (fBi j.succ) 1)=0:=by
       apply sum_eq_zero;intro j _;rw[ms]
       have h0:(RC.mk B n).f p (single (fBi j.succ) 1)=0:=by
        change mkQ (n0 n p) (single (fBi j.succ) 1)=0;rw[mQa,qmk]
        let y1:C(Sd p,n) :=
         ⟨fun t=>⟨fBi j.succ t,⟨j,a7 j.succ t⟩⟩,(fBi j.succ).continuous.subtype_mk _⟩
        exact⟨single y1 1,by rw[SC.ms0];rfl⟩
       rw[h0,smul_zero]
      rw[r0,az];simp only[val_zero,pow_zero,os];change mkQ (n0 n p) (single (fBi 0) 1) =mkQ (n0 n p) ((SC.m z).f p (single (cI (Sd p)) 1));rw[SC.ms0];rfl
     change (RC B n).kH p ⟨(RC.mk B n).f p c,_⟩ =(RC B n).kH p ⟨(RC.map z f).f p ((RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1)),_⟩;congr 1;exact se c0
    change u1 ((leB _ (l p)).symm (((RC.mk B n).HM p) (g.delta p ((RC F B).kH (p+1) u0))))=1;rw[Z,h6];change u1 ((leB _ (l p)).symm ((leB _ (l p)) _))=1;rw[LinearEquiv.symm_apply_apply];exact x9
structure GS (N:ℕ) where
 nV:ℕ
 pos:Fin nV->(Fin N->J)
 sx:Fs (Fs (Fin nV))
 nM:∀σ∈sx,σ.Nonempty
 dC:∀σ∈sx,∀τ⊆σ,τ.Nonempty->τ∈sx
 aI:∀σ∈sx,AffineIndependent J (fun v:σ=>pos v.1)
 iF:∀σ∈sx,∀τ∈sx,convexHull J (pos '' (σ:Set (Fin nV))) ∩convexHull J (pos '' (τ:Set (Fin nV))) =convexHull J (pos '' ((σ∩τ:Fs (Fin nV)):Set (Fin nV)))
namespace GS
variable {N:ℕ} (K:GS N)
def gm (a:Fs (Fin K.nV)):Set (Fin N->J) :=convexHull J (K.pos '' (a:Set (Fin K.nV)))
def cr:Set (Fin N->J) :=⋃a∈K.sx,K.gm a
abbrev Sp (p:ℕ):Type :={σ:Fs (Fin K.nV) // σ∈K.sx/\σ.card=p+1}
def vt {p:ℕ}(a:K.Sp p)(j:Fin (p+1)):Fin K.nV :=a.1.orderEmbOfFin a.2.2 j
lemma vE {p:ℕ}(a:K.Sp p)(j:Fin (p+1)):K.vt a j∈a.1 :=Finset.orderEmbOfFin_mem a.1 a.2.2 j
lemma vM {p:ℕ}(a:K.Sp p):StrictMono (K.vt a) :=(a.1.orderEmbOfFin a.2.2).strictMono
def fc {p:ℕ}(a:K.Sp (p+1))(i:Fin (p+2)):K.Sp p :=⟨a.1.erase (K.vt a i),K.dC a.1 a.2.1 _ (erase_subset _ _) (card_pos.mp (by
    rw[card_erase_of_mem (K.vE a i),a.2.2];omega)),
  by rw[card_erase_of_mem (K.vE a i),a.2.2];omega⟩
lemma o1 {d:Type*}[LinearOrder d]{k:ℕ}(s:Fs d)(hs:s.card=k)(f:Fin k->d)(a:StrictMono f)(b:∀j,f j∈s) :
  ∀j,f j=s.orderEmbOfFin hs j:=by
 let c:Fin k ↪o d:=OrderEmbedding.ofStrictMono f a;have e:c=s.orderEmbOfFin hs:=Finset.orderEmbOfFin_unique' hs (fun j=>b j);intro j;exact congr_fun (ca DFunLike.coe e) j
lemma vert_face {p:ℕ}(a:K.Sp (p+1))(i:Fin (p+2))(j:Fin (p+1)) :
  K.vt (K.fc a i) j=K.vt a (i.succAbove j):=by
 symm;apply o1 (K.fc a i).1 (K.fc a i).2.2 (fun k=>K.vt a (i.succAbove k)) ((K.vM a).comp (Fin.strictMono_succAbove i));intro k;exact mer.mpr ⟨(K.vM a).injective.ne (Fin.succAbove_ne i k),K.vE a _⟩
lemma face_face {p:ℕ}(a:K.Sp (p+2))(i:Fin (p+2))(j:Fin (p+3))(h:i.castSucc < j) :
  K.fc (K.fc a j) i=K.fc (K.fc a i.castSucc) (j.pred (Fin.ne_zero_of_lt h)):=by
 apply se;change (a.1.erase (K.vt a j)).erase (K.vt (K.fc a j) i) =(a.1.erase (K.vt a i.castSucc)).erase (K.vt (K.fc a i.castSucc) (j.pred _));rw[K.vert_face,K.vert_face];have d:j.succAbove i=i.castSucc:=Fin.succAbove_of_castSucc_lt j i h;have c:i.castSucc.succAbove (j.pred (Fin.ne_zero_of_lt h))=j:=(by have b:i.castSucc<=(j.pred (Fin.ne_zero_of_lt h)).castSucc:=(by rw[le_iff_val_le_val,val_castSucc,val_castSucc,Fin.val_pred];have:=Fin.lt_iff_val_lt_val.mp h;simp only[val_castSucc] at this;omega);rw[Fin.succAbove_of_le_castSucc _ _ b,Fin.succ_pred]);rw[d,c,Finset.erase_right_comm]
def chainD (p:ℕ):(K.Sp (p+1) →₀ Q0)→ₗ[Q0](K.Sp p →₀ Q0) :=lsum Q0 fun a =>lsr (lI:Q0→ₗ[Q0]Q0) (∑i:Fin (p+2),(-1:Q0)^i.val•single (K.fc a i) 1)
lemma o2 (p:ℕ)(a:K.Sp (p+1)) : K.chainD p (single a 1) =
   ∑i:Fin (p+2),(-1:Q0)^i.val•single (K.fc a i) 1:=by
 simp[chainD]
lemma chainD_comp_chainD (p:ℕ):(K.chainD p).comp (K.chainD (p+1))=0:=by
 apply lHx;intro q;apply lEr;simp only[lca,lza,lsa,o2,mS,ms,smul_sum,smul_smul];rw[sum_comm]
 have n:∀ (f:Fin (p+2)->Fin (p+3)->(K.Sp p →₀ Q0)),∑i:Fin (p+2),∑j:Fin (p+3),f i j =(∑i:Fin (p+2),∑j∈univ.filter (fun j:Fin (p+3)=>i.castSucc < j),f i j) +
   (∑i:Fin (p+2),∑j∈univ.filter (fun j:Fin (p+3)=>¬ i.castSucc < j),f i j):=by
  intro f;rw[<-sAd];apply fsc0;intro i _;exact (sum_filter_add_sum_filter_not _ _ _).symm
 rw[n]
 have g : (∑i:Fin (p+2),∑j∈univ.filter (fun j:Fin (p+3)=>¬ i.castSucc < j),((-1:Q0)^j.val*(-1:Q0)^i.val)•single (K.fc (K.fc q j) i) (1:Q0)) =-(∑i:Fin (p+2),∑j∈univ.filter (fun j:Fin (p+3)=>i.castSucc < j),
    ((-1:Q0)^j.val*(-1:Q0)^i.val)•single (K.fc (K.fc q j) i) (1:Q0)):=by
  have o:∀ (P:Fin (p+2)->Fin (p+3)->Prop) [∀i j,Decidable (P i j)],(∑i:Fin (p+2),∑j∈univ.filter (P i),((-1:Q0)^j.val*(-1:Q0)^i.val)•single (K.fc (K.fc q j) i) (1:Q0)) =∑x∈univ.sigma (fun i:Fin (p+2)=>univ.filter (P i)),((-1:Q0)^x.2.val*(-1:Q0)^x.1.val)•single (K.fc (K.fc q x.2) x.1) (1:Q0) :=fun P _=>(Finset.sum_sigma univ (fun i=>univ.filter (P i)) (fun x=>((-1:Q0)^x.2.val*(-1:Q0)^x.1.val)•single (K.fc (K.fc q x.2) x.1) (1:Q0))).symm;rw[o,o,<-sum_neg_distrib]
  refine sum_bij (fun (x:Σ _:Fin (p+2),Fin (p+3)) t =>
    let d:x.2<=x.1.castSucc:=le_of_not_gt (mfl.mp (mem_sigma.mp t).2).2;have l:x.2.val < p+2:=lt_of_le_of_lt d x.1.isLt
    ⟨⟨x.2.val,l⟩,x.1.succ⟩)
   (fun x t=>by
    have d:x.2<=x.1.castSucc:=le_of_not_gt (mfl.mp (mem_sigma.mp t).2).2;simp only[mem_sigma,mu,mfl,true_and];rw[Fin.lt_def,val_castSucc,val_succ];have:=le_iff_val_le_val.mp d;simp only[val_castSucc] at this;change x.2.val < x.1.val+1;omega)
   (fun k v h u s=>by
    simp only[Sigma.mk.inj_iff,Fin.mk.injEq,heq_eq_eq] at s;rcases s with ⟨G,L⟩;have z:k.1=h.1:=Fin.succ_injective _ L;have w:k.2=h.2:=Fin.ext G
    cases k;cases h;simp only[Sigma.mk.inj_iff,heq_eq_eq];exact⟨z,w⟩)
   (fun y F=>by
    have l:y.1.castSucc < y.2:=(mfl.mp (mem_sigma.mp F).2).2;refine⟨⟨y.2.pred (Fin.ne_zero_of_lt l),y.1.castSucc⟩,?_,?_⟩
    . simp only[mem_sigma,mu,mfl,true_and];rw[not_lt,le_iff_val_le_val,val_castSucc,val_castSucc,Fin.val_pred];have:=Fin.lt_def.mp l;simp only[val_castSucc] at this;omega
    . exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.succ_pred y.2 (Fin.ne_zero_of_lt l))))
   (fun x t=>by
    have d:x.2<=x.1.castSucc:=le_of_not_gt (mfl.mp (mem_sigma.mp t).2).2;have e:x.2.val < p+2:=lt_of_le_of_lt d x.1.isLt;let a:Fin (p+2):=⟨x.2.val,e⟩;have b:a.castSucc=x.2:=Fin.ext rfl;have r:a.castSucc < x.1.succ:=(by rw[b,Fin.lt_def,val_succ];have:=le_iff_val_le_val.mp d;simp only[val_castSucc] at this;omega);have c:=K.face_face q a x.1.succ r;rw[Fin.pred_succ] at c;rw[b] at c;change ((-1:Q0)^x.2.val*(-1:Q0)^x.1.val)•single (K.fc (K.fc q x.2) x.1) 1 =-(((-1:Q0)^x.1.succ.val*(-1:Q0)^a.val)•single (K.fc (K.fc q x.1.succ) a) 1);rw[c,<-neg_smul];congr 1;simp only[val_succ,a,pow_succ];ring)
 rw[g,add_neg_cancel]
abbrev ch:QC where
 obj p:=K.Sp p →₀ Q0
 d p:=K.chainD p
 d_comp_d p:=K.chainD_comp_chainD p
lemma cG {p:ℕ}(hp:N < p):SS (K.ch.obj p):=by
 have f:IsEmpty (K.Sp p):=by
  refine⟨fun a=>?_⟩
  let e:Fin (p+1)≃a.1 :=
   Equiv.ofBijective (fun j=>⟨K.vt a j,K.vE a j⟩) ((fbic _).mpr ⟨fun o n q=>(K.vM a).injective (ca val q),
      by rw[ccf,card_coe,a.2.2]⟩)
  have c:AffineIndependent J (fun j:Fin (p+1)=>K.pos (K.vt a j)) :=(K.aI a.1 a.2.1).comp_embedding e.toEmbedding;have k:LinearIndependent J (fun j:Fin p=>K.pos (K.vt a j.succ)-K.pos (K.vt a 0)):=(by rw[Fintype.linearIndependent_iff];intro g r;let w:Fin (p+1)->J:=cases (-∑j:Fin p,g j) g;have b:∑i:Fin (p+1),w i=0:=(by rw[Fin.sum_univ_succ];simp[w]);have h:∑i:Fin (p+1),w i•K.pos (K.vt a i)=0:=(by rw[Fin.sum_univ_succ];simp only[w,Fin.cases_zero,Fin.cases_succ,neg_smul,sum_smul];rw[<-sub_eq_neg_add,<-sSd];simpa[smul_sub] using r);have d:=affineIndependent_iff.mp c univ w b h;intro j;exact d j.succ (mu _));have l:=k.fintype_card_le_finrank;rw[ccf,Module.finrank_pi J,ccf] at l;omega
 exact uniqueOfLeft.instSubsingleton
lemma cs {p:ℕ}(hp:N < p):SS (K.ch.H p):=by have c:=K.cG hp;have d:SS (K.ch.cy p):=inferInstance;refine⟨fun x y=>?_⟩;obtain⟨a,rfl⟩:=smq _ x;obtain⟨b,rfl⟩:=smq _ y;rw[sse a b]
lemma cf (p:ℕ):MF Q0 (K.ch.H p):=by have:MF Q0 (K.ch.obj p):=Module.Finite.of_basis (basisSingleOne);have:MF Q0 (K.ch.cy p):=inferInstance;exact Module.Finite.of_surjective (mkQ _) (smq _)
def aS {p:ℕ}(a:K.Sp p):C(Sd p,K.cr) where
 toFun t :=⟨∑j:Fin (p+1),t.val j•K.pos (K.vt a j),miU2.mpr ⟨a.1,a.2.1,(convex_convexHull J _).sum_mem (fun j _=>t.property.1 j) t.property.2 (fun j _=>sch J _ ⟨K.vt a j,K.vE a j,rfl⟩)⟩⟩
 continuous_toFun:=csm (continuous_finsetSum _ fun j _ =>((continuous_apply j).comp csv).smul cc0) _
lemma affSimp_comp_faceMap {p:ℕ}(a:K.Sp (p+1))(i:Fin (p+2)) :
  (K.aS a).comp (a4 i)=K.aS (K.fc a i):=by
 ext t r;change (∑j:Fin (p+2),(a4 i t).val j•K.pos (K.vt a j)) r =(∑k:Fin (p+1),t.val k•K.pos (K.vt (K.fc a i) k)) r;refine congr_fun ?_ r;rw[Fin.sum_univ_succAbove _ i,a7,zs,zA];apply fsc0;intro k _;rw[a6,K.vert_face]
lemma aJ {p:ℕ}(c:K.Sp p):Function.Injective (K.aS c):=by
 intro b a h;have i:∑j:Fin (p+1),b.val j•K.pos (K.vt c j) =∑j:Fin (p+1),a.val j•K.pos (K.vt c j):=ca val h
 let e:Fin (p+1)≃c.1 :=
  Equiv.ofBijective (fun j=>⟨K.vt c j,K.vE c j⟩) ((fbic _).mpr ⟨fun n l o=>(K.vM c).injective (ca val o),
     by rw[ccf,card_coe,c.2.2]⟩)
 have k:AffineIndependent J (fun j:Fin (p+1)=>K.pos (K.vt c j)) :=(K.aI c.1 c.2.1).comp_embedding e.toEmbedding;have f:∑j:Fin (p+1),(b.val j-a.val j)=0:=(by rw[sSd,b.property.2,a.property.2,sS]);have g:∑j:Fin (p+1),(b.val j-a.val j)•K.pos (K.vt c j)=0:=(by simp only[sub_smul,sSd,i,sS]);have d:=affineIndependent_iff.mp k univ (fun j=>b.val j-a.val j) f g;apply se;funext j;exact sub_eq_zero.mp (d j (mu j))
lemma aR {p:ℕ}(e:K.Sp p) :
  sRg (fun t=>(K.aS e t).val)=K.gm e.1:=by
 apply Set.Subset.antisymm
 . rintro _ ⟨t,rfl⟩;exact (convex_convexHull J _).sum_mem (fun j _=>t.property.1 j) t.property.2 (fun j _=>sch J _ ⟨K.vt e j,K.vE e j,rfl⟩)
 . refine convexHull_min ?_ ?_
   . rintro _ ⟨v,r,rfl⟩
     have f:Surjective (fun j:Fin (p+1)=>(⟨K.vt e j,K.vE e j⟩:e.1)) :=((fbic _).mpr ⟨fun o n l=>(K.vM e).injective (ca val l),
        by rw[ccf,card_coe,e.2.2]⟩).2
     obtain⟨j,l⟩:=f ⟨v,r⟩;have h:K.vt e j=v:=ca val l;refine⟨stdSimplex.vertex j,?_⟩;change ∑k:Fin (p+1),(stdSimplex.vertex j:Sd p).val k•K.pos (K.vt e k)=K.pos v;rw[sum_eq_single j]
     . simp[h]
     . intro k _ g;simp[Pi.single_eq_of_ne g]
     . intro i;exact absurd (mu j) i
   ·
    rintro _ ⟨d,rfl⟩ _ ⟨c,rfl⟩ a b u s q
    refine⟨⟨fun j=>a*d.val j+b*c.val j,⟨fun j=>add_nonneg (mNn u (d.property.1 j)) (mNn s (c.property.1 j)),
      by rw[sAd,<-mul_sum,<-mul_sum,
         d.property.2,c.property.2];linarith⟩⟩,?_⟩
    change ∑j:Fin (p+1),(a*d.val j+b*c.val j)•K.pos (K.vt e j) =a•(∑j:Fin (p+1),d.val j•K.pos (K.vt e j)) +b•(∑j:Fin (p+1),c.val j•K.pos (K.vt e j));rw[smul_sum,smul_sum,<-sAd];apply fsc0;intro j _;rw[add_smul,mul_smul,mul_smul]
def ts:QM K.ch (SC K.cr) where
 f p:=lmapDomain Q0 Q0 (K.aS (p:=p))
 comm p:=by apply lHx;intro a;apply lEr;simp only[lca,lsa,lmapDomain_apply,mapDomain_single,b1,o2,mS,ms];apply fsc0;intro i _;congr 1;exact ca (fun f=>single f (1:Q0)) (K.affSimp_comp_faceMap a i)
lemma tS (p:ℕ)(a:K.Sp p) :
  K.ts.f p (single a 1)=single (K.aS a) 1:=by
 simp[ts]
lemma isClosed_geom (b:Fs (Fin K.nV)):IsClosed (K.gm b):=by have a:(K.pos '' (b:Set (Fin K.nV))).Finite:=b.finite_toSet.image K.pos;exact (a.isCompact_convexHull (𝕜:=J)).isClosed
lemma iC:IsClosed K.cr:=by have:K.cr=⋃a:K.sx,K.gm a.1:=(by ext x;simp[cr]);rw[this];exact isClosed_iUnion_of_finite fun a=>K.isClosed_geom a.1
lemma o3 {o j h n i g:QC}{f:QM o j}{d:QM j h}{e:QM n i}{c:QM i g}(b:QE f d)(a:QE e c)(q:QM o n)(p:QM j i)(fC:QM h g)(t:p.comp f=e.comp q)(s:fC.comp d=c.comp p)(r:∀k,Bijective (q.HM k))(l:∀k,Bijective (fC.HM k))(k:ℕ) :
  Bijective (p.HM k):=by
 cases k with
 | zero =>exact a1 (b.delta 0) (f.HM 0) (d.HM 0) (0:h.H 0→ₗ[Q0]PUnit.{1}) (a.delta 0) (e.HM 0) (c.HM 0) (0:g.H 0→ₗ[Q0]PUnit.{1}) (fC.HM 1) (q.HM 0) (p.HM 0) (fC.HM 0) (lI:PUnit.{1}→ₗ[Q0]PUnit.{1}) (b.eA 0) (b.eB 0) (by rw[lRt.mpr b.s0,ker_zero]) (a.eA 0) (a.eB 0) (by rw[lRt.mpr a.s0,ker_zero]) (b.dN a q p fC t s 0) (by rw[<-QM.hc,t,QM.hc]) (by rw[<-QM.hc,s,QM.hc]) (by ext x) (l 1).2 (r 0) (l 0) injective_id
 | succ m =>exact a1 (b.delta (m+1)) (f.HM (m+1)) (d.HM (m+1)) (b.delta m) (a.delta (m+1)) (e.HM (m+1)) (c.HM (m+1)) (a.delta m) (fC.HM (m+2)) (q.HM (m+1)) (p.HM (m+1)) (fC.HM (m+1)) (q.HM m) (b.eA (m+1)) (b.eB (m+1)) (b.eC m) (a.eA (m+1)) (a.eB (m+1)) (a.eC m) (b.dN a q p fC t s (m+1)) (by rw[<-QM.hc,t,QM.hc]) (by rw[<-QM.hc,s,QM.hc]) (b.dN a q p fC t s m) (l (m+2)).2 (r (m+1)) (l (m+1)) (r m).1
abbrev o4 (p:ℕ):QC :=
 { obj:=fun q=>{u:PUnit.{1} // q=p} →₀ Q0
   d:=fun _=>0
   d_comp_d:=fun _=>LinearMap.comp_zero _ }
lemma o5 (p:ℕ){C:QC}(g:QM (RC (Sd p) (n3 p)) C)(R:∀i,Bijective (g.HM i))(c:QM (o4 p) C)(v:c.f p (single ⟨PUnit.unit,rfl⟩ 1) =g.f p ((RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1))) :
  ∀i,Bijective (c.HM i):=by
 let Q:=o4 p;obtain⟨f,L,F⟩:=o0 p;intro i
 by_cases hi:i=p
 . subst i;let d:{u:PUnit.{1} // p=p}:=⟨PUnit.unit,rfl⟩
   let k:Q.H p→ₗ[Q0]Q0 :=
    liftQ (Q.bS p)
     { toFun:=fun z=>z.val d
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl }
     (by intro z hz;rcases hz with ⟨w,Y⟩;have W:z.val=0:=Y.symm;change z.val d=0;rw[W];rfl)
   let o:Q.H p≃ₗ[Q0]Q0 :=
    { toFun:=k
      invFun:=fun r=>Q.kH p ⟨single d r,by
       cases p with
       | zero=>exact mem_top
       | succ m=>rfl⟩
      left_inv:=fun x=>by
       obtain⟨z,rfl⟩:=smq _ x;change Q.kH p _=Q.kH p z;congr 1;apply se;ext u;have hu:u=d:=se rfl;rw[hu];change (single d (z.val d)) d=z.val d;simp
      right_inv:=fun r=>by
       change (single d r) d=r;simp
      map_add':=k.map_add
      map_smul':=k.map_smul }
   let e:C.H p≃ₗ[Q0]Q0 :=
    (leB _ (R p)).symm.trans L
   have l:(e.toLinearMap.comp (c.HM p)).comp o.symm.toLinearMap=lI:=by
    apply lEr;change L ((leB _ (R p)).symm (c.HM p (o.symm 1)))=1
    have q:(RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1) ∈
      (RC (Sd p) (n3 p)).cy p:=by
     cases p with
     | zero=>exact mem_top
     | succ m =>
      change mkQ (n0 (n3 (m+1)) m) (b0 (Sd (m+1)) m (single (cI (Sd (m+1))) 1))=0;rw[b1,mS];apply sum_eq_zero;intro j _;rw[ms,mQa]
      have Z:Submodule.Quotient.mk (p:=n0 (n3 (m+1)) m)
        (single ((cI (Sd (m+1))).comp (a4 j)) 1)=0:=by
       rw[qmk]
       let G:C(Sd m,n3 (m+1)) :=
        ⟨fun t=>⟨a4 j t,⟨j,a7 j t⟩⟩,(a4 j).continuous.subtype_mk _⟩
       exact⟨single G 1,by rw[SC.ms0];rfl⟩
      rw[Z,smul_zero]
    have s:c.HM p (o.symm 1) =(leB _ (R p)) ((RC (Sd p) (n3 p)).kH p
        ⟨(RC.mk (Sd p) (n3 p)).f p (single (cI (Sd p)) 1),q⟩):=by
     change C.kH p _=C.kH p _;congr 1;apply se;exact v
    rw[s,LinearEquiv.symm_apply_apply];exact F
   have h:Bijective ((e.toLinearMap.comp (c.HM p)).comp o.symm.toLinearMap):=(by rw[l];exact bijective_id)
   have n:Bijective (e.toLinearMap.comp (c.HM p)):=by
    have:e.toLinearMap.comp (c.HM p) =
      ((e.toLinearMap.comp (c.HM p)).comp o.symm.toLinearMap).comp o.toLinearMap:=by
     ext x;simp
    rw[this];exact h.comp o.bijective
   have:c.HM p=e.symm.toLinearMap.comp (e.toLinearMap.comp (c.HM p)):=(by ext x;simp);rw[this];exact e.symm.bijective.comp n
 . have U:SS (Q.H i):=(by have P:IsEmpty {u:PUnit.{1} // i=p}:=⟨fun x=>hi x.2⟩;have V:SS (Q.obj i):=uniqueOfLeft.instSubsingleton;have X:SS (Q.cy i):=inferInstance;refine⟨fun x y=>?_⟩;obtain⟨a,rfl⟩:=smq _ x;obtain⟨b,rfl⟩:=smq _ y;rw[sse a b]);have h1:SS ((RC (Sd p) (n3 p)).H i):=f i hi;have T:SS (C.H i) :=(leB _ (R i)).symm.toEquiv.subsingleton;exact⟨fun _ _ _=>sse _ _,fun _=>⟨0,sse _ _⟩⟩
lemma tb (K:GS N) :
  ∀i:ℕ,Bijective (K.ts.HM i):=by
 suffices h:∀ (m:ℕ) (K:GS N),K.sx.card=m->∀i:ℕ,Bijective (K.ts.HM i) from h K.sx.card K rfl
 intro m
 induction m with
 | zero =>
  intro K h6 i;have G:K.sx=∅:=card_eq_zero.mp h6;have qh:IsEmpty (K.Sp i):=⟨fun n=>notMem_empty n.1 (G ▸ n.2.1)⟩
  have qg:IsEmpty K.cr:=⟨fun x=>by
   rcases miU2.mp x.2 with ⟨n,qe,_⟩;rw[G] at qe;exact notMem_empty _ qe⟩
  have qj:SS (K.ch.H i):=(by have:SS (K.ch.obj i):=uniqueOfLeft.instSubsingleton;have:SS (K.ch.cy i):=inferInstance;refine⟨fun x y=>?_⟩;obtain⟨a,rfl⟩:=smq _ x;obtain⟨b,rfl⟩:=smq _ y;rw[sse a b]);have qi:SS ((SC K.cr).H i):=SC.hm i;exact⟨fun _ _ _=>sse _ _,fun y=>⟨0,sse _ _⟩⟩
 | succ m ih =>
  intro K h6;have qo:K.sx.Nonempty:=card_pos.mp (by omega);obtain⟨d,r,w⟩:=exists_max_image K.sx Finset.card qo;have X:0 < d.card:=card_pos.mpr (K.nM d r);obtain⟨p,hp_card⟩:∃p,d.card=p+1:=Nat.exists_eq_succ_of_ne_zero X.ne';let n:K.Sp p:=⟨d,r,hp_card⟩
  let K':GS N :=
   { nV:=K.nV
     pos:=K.pos
     sx:=K.sx.erase d
     nM:=fun g o=>K.nM g (mem_of_mem_erase o)
     dC:=fun g o η hh h4=>by
      refine mer.mpr ⟨?_,K.dC g (mem_of_mem_erase o) η hh h4⟩;intro u0;have qu:d.card<=g.card:=u0 ▸ card_le_card hh;have qd:g.card<=d.card:=w g (mem_of_mem_erase o);have W:g=d:=(Finset.eq_of_subset_of_card_le (u0 ▸ hh) qd).symm;exact (mer.mp o).1 W
     aI:=fun g o=>K.aI g (mem_of_mem_erase o)
     iF:=fun z5 y5 z4 y4 =>
      K.iF z5 (mem_of_mem_erase y5) z4 (mem_of_mem_erase y4) }
  have p2:K'.sx.card=m:=(by change (K.sx.erase d).card=m;rw[card_erase_of_mem r,h6];omega);have t0:∀i,Bijective (K'.ts.HM i):=ih K' p2;let i0:∀q,K'.Sp q->K.Sp q:=fun q g=>⟨g.1,mem_of_mem_erase g.2.1,g.2.2⟩;have V:∀q,Function.Injective (i0 q):=fun q _ _ h =>se (ca (fun x:K.Sp q=>x.1) h);have y3:∀q (g:K'.Sp (q+1)) (j:Fin (q+2)),i0 q (K'.fc g j)=K.fc (i0 (q+1) g) j:=fun _ _ _=>se rfl
  let y1:QM K'.ch K.ch :=
   { f:=fun q=>lmapDomain Q0 Q0 (i0 q)
     comm:=fun q=>by
      apply lHx;intro g;apply lEr;simp only[lca,lsa,lmapDomain_apply,mapDomain_single,o2,mS,ms];apply fsc0;intro j _;congr 1 }
  let Q:QC:=o4 p
  let h7:QM K.ch Q :=
   { f:=fun q =>
      lsum Q0 fun g:K.Sp q =>
       if h:g.1=d then
        lsr (lI:Q0→ₗ[Q0]Q0) (single (⟨PUnit.unit,by have:=g.2.2;rw[h,hp_card] at this;omega⟩:{u:PUnit.{1} // q=p}) (1:Q0))
       else 0
     comm:=fun q=>by
      apply lHx;intro g;apply lEr
      by_cases hq:q=p
      . subst hq
        exfalso
        have qp:=w g.1 g.2.1;rw[g.2.2,hp_card] at qp;omega
      . have G:IsEmpty {u:PUnit.{1} // q=p}:=⟨fun x=>hq x.2⟩;have x9:SS (Q.obj q):=uniqueOfLeft.instSubsingleton;exact sse _ _ }
  have e:∀ (q:ℕ) (g:K.Sp q),h7.f q (single g 1) =if h:g.1=d then
      single (⟨PUnit.unit,by have:=g.2.2;rw[h,hp_card] at this;omega⟩:{u:PUnit.{1} // q=p}) (1:Q0)
     else 0:=fun q g=>by
   simp only[h7,lSg]
   split_ifs <;> simp
  have qc:QE y1 h7:=by
   constructor
   . intro q;exact mapDomain_injective (V q)
   . intro q y
     by_cases hq:q=p
     . subst q;let z:{u:PUnit.{1} // p=p}:=⟨PUnit.unit,rfl⟩;refine⟨single n (y z),?_⟩;have hy:y=y z•single z 1:=(by ext u;have hu:u=z:=se rfl;rw[hu];change y z=(y z•single z (1:Q0)) z;rw[Finsupp.smul_apply,sEs,smul_eq_mul,mO]);have z9:single n (y z)=y z•single n (1:Q0):=(by rw[smul_single,smul_eq_mul,mO]);rw[z9,ms,e,dif_pos rfl];exact hy.symm
     . have G:IsEmpty {u:PUnit.{1} // q=p}:=⟨fun x=>hq x.2⟩;have x9:SS (Q.obj q):=uniqueOfLeft.instSubsingleton;exact⟨0,sse _ _⟩
   . intro q;ext c;simp only[LinearMap.mem_range,mKr];constructor
     . rintro⟨a,rfl⟩;have z2:a=∑g∈a.support,a g•single g 1:=(by ext g;by_cases h:a g=0 <;> simp[h,fsa]);rw[z2,mS,mS];apply sum_eq_zero;intro g _;rw[ms,ms];simp only[y1,lmapDomain_apply,mapDomain_single];rw[e,dif_neg (mer.mp g.2.1).1,smul_zero]
     . intro hc
       have z0:∀g∈c.support,g.1≠d:=by
        intro g o W;have hq:q=p:=(by have:=g.2.2;rw[W,hp_card] at this;omega);subst q;have w0:g=n:=se W;rw[w0] at o
        have v0:h7.f p c ⟨PUnit.unit,rfl⟩=c n:=by
         have T:c=∑η∈c.support,c η•single η 1:=(by ext η;by_cases h:c η=0 <;> simp[h,fsa])
         have y7:h7.f p c=∑η∈c.support,c η•h7.f p (single η 1):=by
          conv_lhs=>rw[T]
          rw[mS];apply fsc0;intro η _;exact ms _ _ _
         rw[y7,finsetSum_apply,sum_eq_single n]
         . rw[Finsupp.smul_apply,e,dif_pos rfl];simp
         . intro η _ h4;rw[Finsupp.smul_apply,e,dif_neg (fun h=>h4 (se h))];simp
         . intro hk;exact absurd o hk
        rw[hc,Finsupp.zero_apply] at v0;exact mem_support_iff.mp o v0.symm
       let a:K'.ch.obj q :=
        lsum Q0 (fun g:K.Sp q =>
         if h:g.1≠d then
          lsr (lI:Q0→ₗ[Q0]Q0) (single ⟨g.1,mer.mpr ⟨h,g.2.1⟩,g.2.2⟩ (1:Q0))
         else 0) c
       refine⟨a,?_⟩;have T:c=∑g∈c.support,c g•single g 1:=(by ext g;by_cases h:c g=0 <;> simp[h,fsa]);dsimp only[a,y1]
       conv_lhs=>rw[T]
       conv_rhs=>rw[T]
       rw[mS,mS];apply fsc0;intro g o;simp only[ms,lSg,dif_pos (z0 g o),sra,lia,os,lmapDomain_apply,mapDomain_single];rfl
  let L:Set K.cr:={x|x.val∈K'.cr};have h2:IsClosed L:=K'.iC.preimage csv;have h3:∀x:K'.cr,x.val∈K.cr:=fun x=>(by rcases miU2.mp x.2 with ⟨g,o,hx⟩;exact miU2.mpr ⟨g,mem_of_mem_erase o,hx⟩)
  let eL:K'.cr≃ₜL :=
   { toFun:=fun x=>⟨⟨x.val,h3 x⟩,x.property⟩
     invFun:=fun y=>⟨y.val.val,y.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=(cs1 _).subtype_mk _
     continuous_invFun:=(cc1 csv).subtype_mk _ }
  let z3:C(K'.cr,L):=⟨eL,eL.continuous⟩;let p0:QM K'.ch (SC L):=(SC.m z3).comp K'.ts;have h0:∀i,Bijective (p0.HM i):=fun i=>(by rw[QM.hc];have z1:Bijective ((SC.m z3).HM i) :=(SC.he eL.toHomotopyEquiv i).bijective;exact z1.comp (t0 i))
  let i1:QM Q (RC K.cr L) :=
   { f:=fun q =>
      lsum Q0 fun u:{u:PUnit.{1} // q=p} =>lsr (lI:Q0→ₗ[Q0]Q0) ((RC.mk K.cr L).f q (single (K.aS (u.2 ▸ n)) 1))
     comm:=fun q=>by
      apply lHx;intro u;apply lEr;simp only[lca,lza,lsa,mz,lSg,sra,lia,os];have hq:q+1=p:=u.2;subst hq;change mkQ (n0 L q) (b0 K.cr q (single (K.aS n) 1))=0;rw[b1,mS];apply sum_eq_zero;intro j _;rw[ms,mQa]
      have Z:Submodule.Quotient.mk (p:=n0 L q)
        (single ((K.aS n).comp (a4 j)) 1)=0:=by
       rw[qmk,K.affSimp_comp_faceMap n j]
       have h5:(K.fc n j).1∈K'.sx :=mer.mpr ⟨fun y2=>by
         have h1:=(K.fc n j).2.2;rw[y2,hp_card] at h1;omega,
         (K.fc n j).2.1⟩
       let hg:K'.Sp q:=⟨(K.fc n j).1,h5,(K.fc n j).2.2⟩;refine⟨single (z3.comp (K'.aS hg)) 1,?_⟩;rw[SC.ms0];congr 1
      rw[Z,smul_zero] }
  have qb:K.ts.comp y1 =
    (SC.m (⟨val,csv⟩:C(L,K.cr))).comp p0:=by
   apply QM.ext;funext q;apply lHx;intro g;apply lEr;simp only[QM.comp,lca,lsa,y1,p0,lmapDomain_apply,mapDomain_single];rw[tS,K'.tS,SC.ms0,SC.ms0];congr 1
  have qa:i1.comp h7=(RC.mk K.cr L).comp K.ts:=by
   apply QM.ext;funext q;apply lHx;intro g;apply lEr;simp only[QM.comp,lca,lsa,e];rw[tS]
   by_cases o:g.1=d
   . have hq:q=p:=(by have:=g.2.2;rw[o,hp_card] at this;omega);subst q;have w0:g=n:=se o;subst w0;rw[dif_pos rfl]
     change (lsum Q0 fun u:{u:PUnit.{1} // p=p} =>
      lsr (lI:Q0→ₗ[Q0]Q0) ((RC.mk K.cr L).f p (single (K.aS (u.2 ▸ n)) 1)))
      (single ⟨PUnit.unit,rfl⟩ 1)=_
     rw[lSg];simp
   . rw[dif_neg o,mz];symm;change mkQ (n0 L q) (single (K.aS g) 1)=0;rw[mQa,qmk];let hg:K'.Sp q:=⟨g.1,mer.mpr ⟨o,g.2.1⟩,g.2.2⟩;refine⟨single (z3.comp (K'.aS hg)) 1,?_⟩;rw[SC.ms0];congr 1
  have f0:(K.aS n) '' n3 p=sRg (K.aS n)∩L:=by
   ext x;constructor
   . rintro⟨t,⟨j,hj⟩,rfl⟩;refine⟨mem_range_self t,?_⟩
     cases p with
     | zero =>
      exfalso
      have T:=t.property.2;rw[Fin.sum_univ_one] at T;rw[Fin.eq_zero j,T] at hj;exact one_ne_zero hj
     | succ m =>
      have h5:(K.fc n j).1∈K'.sx :=mer.mpr ⟨fun y2=>by
        have h1:=(K.fc n j).2.2;rw[y2,hp_card] at h1;omega,
        (K.fc n j).2.1⟩
      refine miU2.mpr ⟨(K.fc n j).1,h5,?_⟩;have z8:∑k:Fin (m+1),t.val (j.succAbove k)=1:=(by have h:=t.property.2;rw[Fin.sum_univ_succAbove _ j,hj,zA] at h;exact h)
      have y2:(K.aS n t).val =
        ∑k:Fin (m+1),t.val (j.succAbove k)•K.pos (K.vt (K.fc n j) k):=by
       change ∑l:Fin (m+2),t.val l•K.pos (K.vt n l)=_;rw[Fin.sum_univ_succAbove _ j,hj,zs,zA];apply fsc0;intro k _;rw[K.vert_face]
      rw[y2];exact (convex_convexHull J _).sum_mem (fun k _=>t.property.1 _) z8 (fun k _=>sch J _ ⟨K.vt (K.fc n j) k,K.vE _ k,rfl⟩)
   . rintro⟨⟨t,rfl⟩,hxL⟩;rcases miU2.mp hxL with ⟨g,U,i2⟩;have c0:g∈K.sx:=mem_of_mem_erase U;have y6:g≠d:=(mer.mp U).1;have hl:(K.aS n t).val∈K.gm d:=(by rw[<-K.aR n];exact mem_range_self t);have r1:(K.aS n t).val∈K.gm (d∩g):=(by have y0:(K.aS n t).val∈K.gm d∩K.gm g:=⟨hl,i2⟩;dsimp only[gm] at y0 ⊢;rw[K.iF d r g c0] at y0;exact y0);have p1:¬ d⊆g:=(by intro x9;exact y6 (Finset.eq_of_subset_of_card_le x9 (w g c0)).symm);obtain⟨v,hr,ho⟩:=Finset.not_subset.mp p1
     have u1:Surjective (fun j:Fin (p+1)=>(⟨K.vt n j,K.vE n j⟩:d)) :=((fbic _).mpr ⟨fun qt qs hj=>(K.vM n).injective (ca val hj),
        by rw[ccf,card_coe,hp_card]⟩).2
     obtain⟨F,hd⟩:=u1 ⟨v,hr⟩;have f2:K.vt n F=v:=ca val hd
     have Y:K.gm (d∩g) ⊆
       (fun s:Sd p=>(K.aS n s).val) '' {s:Sd p|s.val F=0}:=by
      refine convexHull_min ?_ ?_
      . rintro _ ⟨u,hu,rfl⟩;have hw:u∈d:=(mem_inter.mp hu).1;have hv:u∈g:=(mem_inter.mp hu).2;obtain⟨j,hj⟩:=u1 ⟨u,hw⟩;have qf:K.vt n j=u:=ca val hj;have hf:j≠F:=(by intro h;apply ho;have:u=v:=qf.symm.trans ((ca (K.vt n) h).trans f2);exact this ▸ hv);refine⟨stdSimplex.vertex j,?_,?_⟩
        . simp[Pi.single_eq_of_ne hf.symm]
        . change ∑k:Fin (p+1),(stdSimplex.vertex j:Sd p).val k•K.pos (K.vt n k)=K.pos u;rw[sum_eq_single j]
          . simp[qf]
          . intro k _ qq;simp[Pi.single_eq_of_ne qq]
          . intro qr;exact absurd (mu j) qr
      . rintro _ ⟨R,z7,rfl⟩ _ ⟨P,z6,rfl⟩ a b ha hb qv;have y9:R.val F=0:=z7;have y8:P.val F=0:=z6
        refine⟨⟨fun k=>a*R.val k+b*P.val k,⟨fun k=>add_nonneg (mNn ha (R.property.1 k)) (mNn hb (P.property.1 k)),
          by rw[sAd,<-mul_sum,<-mul_sum,
             R.property.2,P.property.2];linarith⟩⟩,
         by change a*R.val F+b*P.val F=0;rw[y9,y8];ring,?_⟩
        change ∑k:Fin (p+1),(a*R.val k+b*P.val k)•K.pos (K.vt n k) =a•(∑k:Fin (p+1),R.val k•K.pos (K.vt n k)) +b•(∑k:Fin (p+1),P.val k•K.pos (K.vt n k));rw[smul_sum,smul_sum,<-sAd];apply fsc0;intro k _;rw[add_smul,mul_smul,mul_smul]
     rcases Y r1 with ⟨s,qn,qm⟩;have ql:s=t:=K.aJ n (se qm);exact⟨t,⟨F,ql ▸ qn⟩,rfl⟩
  have r0:sRg (K.aS n)∪L=Set.univ:=by
   ext x;simp only[mUn,smu,iff_true];rcases miU2.mp x.2 with ⟨g,o,i2⟩
   by_cases h:g=d
   . left
     subst h;have qk:x.val∈sRg (fun t=>(K.aS n t).val):=(by rw[K.aR n];exact i2);rcases qk with ⟨t,ht⟩;exact⟨t,se ht⟩
   . right
     exact miU2.mpr ⟨g,mer.mpr ⟨h,o⟩,i2⟩
  have r2:=n8 p L h2 (K.aS n) (K.aJ n) f0 r0
  have f1:∀i,Bijective (i1.HM i) :=o5 p _ r2 i1 (by
    change (lsum Q0 fun u:{u:PUnit.{1} // p=p} =>
     lsr (lI:Q0→ₗ[Q0]Q0) ((RC.mk K.cr L).f p (single (K.aS (u.2 ▸ n)) 1)))
     (single ⟨PUnit.unit,rfl⟩ 1) =
     mkQ (n0 L p) ((SC.m (K.aS n)).f p (single (cI (Sd p)) 1))
    rw[lSg,SC.ms0];simp only[sra,lia,os];rfl)
  exact o3 qc (RC.sE K.cr L) p0 K.ts i1
   qb qa h0 f1
end GS
lemma o6 {U V W:Type*}[ACG U][Module Q0 U][MF Q0 U][ACG V][Module Q0 V][MF Q0 V][ACG W][Module Q0 W][MF Q0 W](i:U→ₗ[Q0]V)(p:V→ₗ[Q0]W)(hi:Function.Injective i)(hp:Surjective p)(t:range i=ker p)(z:U→ₗ[Q0]U)(f:V→ₗ[Q0]V)(F:W→ₗ[Q0]W)(X:f.comp i=i.comp z)(T:p.comp f=F.comp p) :
  lTr Q0 V f=lTr Q0 U z+lTr Q0 W F:=by
 obtain⟨s,hs⟩:=p.exists_rightInverse_of_surjective (lRt.mpr hp);have n:∀w,p (s w)=w:=fun w=>lcf hs w;let d:U×W→ₗ[Q0]V:=i.comp (LinearMap.fst Q0 U W)+s.comp (LinearMap.snd Q0 U W);have b:Function.Injective d:=(by rw[injective_iff_map_eq_zero];rintro⟨u,w⟩ h;have r:p (i u+s w)=0:=(by change p (d (u,w))=0;rw[h,mz]);rw[ma,n] at r;have G:p (i u)=0:=(by have:i u∈ker p:=(by rw[<-t];exact⟨u,rfl⟩);exact this);rw[G,zA] at r;subst r;have L:i u=0:=(by simpa[d] using h);exact Prod.ext (hi (L.trans (mz i).symm)) rfl);have a:Surjective d:=(by intro v;have o:v-s (p v)∈ker p:=(by change p (v-s (p v))=0;rw[mB,n,sS]);rw[<-t] at o;rcases o with ⟨u,hu⟩;refine⟨(u,p v),?_⟩;change i u+s (p v)=v;rw[hu,sub_add_cancel]);let e:(U×W)≃ₗ[Q0]V:=leB d ⟨b,a⟩;let g:U×W→ₗ[Q0]U×W:=e.symm.toLinearMap.comp (f.comp e.toLinearMap);have j:lTr Q0 V f=lTr Q0 (U×W) g:=(by have q:f=e.conj g:=(by ext v;simp[g,conj_apply]);rw[q,LinearMap.trace_conj']);have l:∀u:U,g (u,0)=(z u,0):=(by intro u;apply e.injective;simp only[g,lca,LinearEquiv.coe_coe,apply_symm_apply];change f (i u+s 0)=i (z u)+s 0;rw[mz,az,az];exact lcf X u)
 have k:∀w:W,(g (0,w)).2=F w:=by
  intro w;have P:e (g (0,w))=f (s w):=(by simp only[g,lca,LinearEquiv.coe_coe,apply_symm_apply];change f (i 0+s w)=f (s w);rw[mz,zA]);have c:=ca p P;have y:p (e (g (0,w)))=(g (0,w)).2:=(by change p (i (g (0,w)).1+s (g (0,w)).2)=(g (0,w)).2;rw[ma,n];have Y:p (i (g (0,w)).1)=0:=(by have:i (g (0,w)).1∈ker p:=(by rw[<-t];exact⟨_,rfl⟩);exact this);rw[Y,zA]);rw[y] at c;rw[c]
  exact lcf T (s w) |> fun h=>by
   simp only[lca] at h;rw[h,n]
 let R:=Module.Basis.ofVectorSpace Q0 U;let Q:=Module.Basis.ofVectorSpace Q0 W;let x:=R.prod Q;rw[j,trace_eq_matrix_trace Q0 x g,trace_eq_matrix_trace Q0 R z,trace_eq_matrix_trace Q0 Q F];simp only[Matrix.trace,Matrix.diag,Fintype.sum_sum_type];congr 1
 . apply fsc0;intro α _;rw[toMatrix_apply,toMatrix_apply];simp only[x,Module.Basis.prod_apply,LinearMap.coe_inl,Sum.elim_inl,Function.comp_apply,l];simp
 . apply fsc0;intro Z _;rw[toMatrix_apply,toMatrix_apply];simp only[x,Module.Basis.prod_apply,LinearMap.coe_inr];simp[k]
lemma o7 (C:QC)(D:ℕ)(d:∀i,MF Q0 (C.obj i))(s:∀i,D < i->SS (C.obj i))(T:QM C C) : ∑i∈frg (D+1),(-1:Q0)^i*lTr Q0 (C.obj i) (T.f i) =
  ∑i∈frg (D+1),(-1:Q0)^i*lTr Q0 (C.H i) (T.HM i):=by
 let TZ:∀i,C.cy i→ₗ[Q0]C.cy i:=fun i =>
  (T.f i).restrict fun x l=>by
   cases i with
   | zero=>exact mem_top
   | succ k =>change C.d k (T.f (k+1) x)=0;have hc:=lcf (T.comm k) x;simp only[lca] at hc;rw[hc,l,mz]
 let TB:∀i,C.bd i→ₗ[Q0]C.bd i:=fun i =>
  (T.f i).restrict fun x l=>by
   rcases l with ⟨y,rfl⟩;refine⟨T.f (i+1) y,?_⟩;exact lcf (T.comm i) y
 have c:∀i,MF Q0 (C.cy i):=fun i=>by have:=d i;infer_instance
 have e:∀i,MF Q0 (C.bd i):=fun i=>by have:=d i;infer_instance
 have p:∀i,MF Q0 (C.H i):=fun i=>(by have:=c i;exact Module.Finite.of_surjective (mkQ _) (smq _))
 have f:∀i,lTr Q0 (C.cy i) (TZ i) =
   lTr Q0 (C.bd i) (TB i)+lTr Q0 (C.H i) (T.HM i):=by
  intro i;have:=c i;have:=e i;have:=p i
  let g:C.bd i→ₗ[Q0]C.cy i :=
   { toFun:=fun b=>⟨b.val,C.bL i b.property⟩
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
  apply o6 g (mkQ (C.bS i))
  . intro a b h;exact se (ca (fun z:C.cy i=>z.val) h)
  . exact smq _
  . rw[ker_mkQ];ext z;simp only[LinearMap.mem_range,QC.bS,Submodule.mem_comap,Submodule.coe_subtype];constructor
    . rintro⟨b,rfl⟩;exact b.property
    . intro hz;exact⟨⟨z.val,hz⟩,rfl⟩
  . ext b;rfl
  . ext z;rfl
 have F:lTr Q0 (C.obj 0) (T.f 0)=lTr Q0 (C.cy 0) (TZ 0):=(by have:=d 0;have:=c 0;have t:C.cy 0=⊤:=rfl;let e0:C.cy 0≃ₗ[Q0]C.obj 0:=LinearEquiv.ofTop (C.cy 0) t;have q:T.f 0=e0.conj (TZ 0):=(by ext x;rfl);rw[q,LinearMap.trace_conj'])
 have j:∀k,lTr Q0 (C.obj (k+1)) (T.f (k+1)) =
   lTr Q0 (C.cy (k+1)) (TZ (k+1))+lTr Q0 (C.bd k) (TB k):=by
  intro k;have:=d (k+1);have:=c (k+1);have:=e k
  let r:C.obj (k+1)→ₗ[Q0]C.bd k :=
   (C.d k).codRestrict (C.bd k) (fun x=>⟨x,rfl⟩)
  apply o6 (C.cy (k+1)).subtype r
  . exact Subtype.val_injective
  . rintro⟨_,x,rfl⟩;exact⟨x,rfl⟩
  . ext x;rw[Submodule.range_subtype,mKr];constructor
    . intro l;apply se;exact l
    . intro l;exact ca val l
  . ext z;rfl
  . ext x;exact lcf (T.comm k) x
 have G:lTr Q0 (C.bd D) (TB D)=0:=by
  have w:SS (C.obj (D+1)):=s (D+1) (Nat.lt_succ_self D)
  have v:SS (C.bd D):=⟨fun a b=>by
   apply se;rcases a.property with ⟨x,l⟩;rcases b.property with ⟨y,P⟩;rw[<-l,<-P,sse x y]⟩
  have u:TB D=0:=lEx fun _=>sse _ _;rw[u,mz]
 have o:∀m,∑i∈frg (m+1),(-1:Q0)^i*lTr Q0 (C.obj i) (T.f i) =(∑i∈frg (m+1),(-1:Q0)^i*lTr Q0 (C.H i) (T.HM i)) +
   (-1:Q0)^m*lTr Q0 (C.bd m) (TB m):=by
  intro m
  induction m with
  | zero =>change ∑i∈frg 1,(-1:Q0)^i*lTr Q0 (C.obj i) (T.f i) =(∑i∈frg 1,(-1:Q0)^i*lTr Q0 (C.H i) (T.HM i)) +(-1:Q0)^0*lTr Q0 (C.bd 0) (TB 0);rw[Finset.sum_range_one,Finset.sum_range_one,pow_zero,oM,oM,oM,F,f 0];ring
  | succ k L =>rw[sum_range_succ (n:=k+1),sum_range_succ (n:=k+1),L,j k,f (k+1),pow_succ];ring
 rw[o D,G,mZ,az]
lemma o8 {a:Type*}[Fintype a][DecidableEq a](f:(a →₀ Q0)→ₗ[Q0](a →₀ Q0))(c:∀i:a,f (single i 1) i=0) :
  lTr Q0 (a →₀ Q0) f=0:=by
 let b:Module.Basis a Q0 (a →₀ Q0):=basisSingleOne;rw[trace_eq_matrix_trace Q0 b f];simp only[Matrix.trace,Matrix.diag];apply sum_eq_zero;intro i _;rw[toMatrix_apply];exact c i
namespace GS
variable {N:ℕ}
def Sx (K:GS N)(S:Fs (Fs (Fin K.nV)))(a:S⊆K.sx)(c:∀d∈S,∀e⊆d,e.Nonempty->e∈S):GS N where
 nV:=K.nV
 pos:=K.pos
 sx:=S
 nM:=fun d b=>K.nM d (a b)
 dC:=c
 aI:=fun d b=>K.aI d (a b)
 iF:=fun d b e f=>K.iF d (a b) e (a f)
def sI {K:GS N}{S:Fs (Fs (Fin K.nV))}(a:S⊆K.sx)(b:∀c∈S,∀τ⊆c,τ.Nonempty->τ∈S) : QM (K.Sx S a b).ch K.ch where
 f p:=lmapDomain Q0 Q0 (fun c=>⟨c.1,a c.2.1,c.2.2⟩)
 comm p:=by apply lHx;intro c;apply lEr;simp only[lca,lsa,lmapDomain_apply,mapDomain_single,o2,mS,ms];apply fsc0;intro i _;congr 1
def aug (K:GS N):K.ch.obj 0→ₗ[Q0]Q0 :=lsum Q0 fun _=>lI
lemma a0 (K:GS N):K.aug.comp (K.ch.d 0)=0:=by apply lHx;intro a;apply lEr;simp only[lca,lza,lsa,o2,mS,ms,aug,lSg,lia,smul_eq_mul,mO];rw[Fin.sum_univ_two];norm_num
def o9 (X:Type)[TS X]:(SC X).obj 0→ₗ[Q0]Q0 :=lsum Q0 fun _=>lI
lemma sA (K:GS N) :
  (o9 K.cr).comp (K.ts.f 0)=K.aug:=by
 apply lHx;intro a;apply lEr;simp only[lca,lsa];rw[K.tS];simp only[o9,aug,lSg,lia]
lemma p3 {C:Set (Fin N->J)}(j:Convex J C)(n:C.Nonempty) : (∀z:(SC C).obj 0,o9 C z=0->∃b:(SC C).obj 1,(SC C).d 0 b=z)/\(∀ (p:ℕ) (z:(SC C).obj (p+1)),(SC C).d p z=0->
   ∃b:(SC C).obj (p+2),(SC C).d (p+1) b=z):=by
 obtain⟨x0,hx1⟩:=n;let k:C:=⟨x0,hx1⟩;have e:=n6 j k;let eC:=n5 k e;constructor
 . intro z hz;have a:z∈(SC C).cy 0:=mem_top
   have i:SC.hz ((SC.he eC 0)
     ((SC C).kH 0 ⟨z,a⟩))=o9 C z:=by
    have g:z=∑d∈z.support,z d•single d 1:=(by ext d;by_cases h:z d=0 <;> simp[h,fsa])
    have o:(SC C).kH 0 ⟨z,a⟩ =
      ∑d∈z.support,z d•(SC C).kH 0 ⟨single d 1,mem_top⟩:=by
     have f:(⟨z,a⟩:(SC C).cy 0) =
       ∑d∈z.support,z d•(⟨single d 1,mem_top⟩:(SC C).cy 0):=by
      apply se;simpa using g
     rw[f,mS];apply fsc0;intro d _;exact ms _ _ _
    rw[o,mS,mS]
    conv_rhs=>rw[g]
    rw[mS];apply fsc0;intro d _;rw[ms,ms,ms];congr 1;have c:single d (1:Q0)∈(SC C).cy 0:=mem_top
    have s:(SC.m eC.toFun).HM 0 ((SC C).kH 0 ⟨single d 1,c⟩) =
      (SC PUnit.{1}).kH 0 ⟨single (cmC (Sd 0) PUnit.unit) 1,mem_top⟩:=by
     change (SC PUnit.{1}).kH 0 _=_;congr 1;apply se;change (SC.m eC.toFun).f 0 (single d 1)=_;rw[SC.ms0];congr 1
    change SC.hz ((SC.m eC.toFun).HM 0 ((SC C).kH 0 ⟨single d 1,c⟩))=_;rw[s];change (single (cmC (Sd 0) PUnit.unit) (1:Q0)) (cmC (Sd 0) PUnit.unit)=o9 C (single d 1);simp[o9]
   rw[hz] at i;have l:(SC C).kH 0 ⟨z,a⟩=0 :=(SC.he eC 0).injective (SC.hz.injective (i.trans (mz _).symm));rw[QC.kZ] at l;rcases l with ⟨b,q⟩;exact⟨b,q⟩
 . intro p z hz;have r:=SC.H_succ_subsingleton_of_contractible k e p;have l:(SC C).kH (p+1) ⟨z,hz⟩=0:=sse _ _;rw[QC.kZ] at l;rcases l with ⟨b,q⟩;exact⟨b,q⟩
lemma chain_acyclic_of_convex (K:GS N)(d:Convex J K.cr)(h:K.cr.Nonempty) : (∀z:K.ch.obj 0,K.aug z=0->∃b:K.ch.obj 1,K.ch.d 0 b=z)/\(∀ (p:ℕ) (z:K.ch.obj (p+1)),K.ch.d p z=0->
   ∃b:K.ch.obj (p+2),K.ch.d (p+1) b=z):=by
 have a:=p3 d h;constructor
 . intro z hz;have g:o9 K.cr (K.ts.f 0 z)=0:=(by have:=lcf K.sA z;simp only[lca] at this;rw[this,hz]);obtain⟨k,e⟩:=a.1 (K.ts.f 0 z) g;have j:K.ts.HM 0 (K.ch.kH 0 ⟨z,mem_top⟩)=0:=(by change (SC K.cr).kH 0 ⟨K.ts.f 0 z,mem_top⟩=0;rw[QC.kZ];exact⟨k,e⟩);have c:K.ch.kH 0 ⟨z,mem_top⟩=0 :=(K.tb 0).1 (j.trans (mz _).symm);rw[QC.kZ] at c;rcases c with ⟨b,i⟩;exact⟨b,i⟩
 . intro p z hz;have j:K.ts.HM (p+1) (K.ch.kH (p+1) ⟨z,hz⟩)=0:=(by have f:(SC K.cr).d p (K.ts.f (p+1) z)=0:=(by have hc:=lcf (K.ts.comm p) z;simp only[lca] at hc;rw[hc,hz,mz]);obtain⟨k,e⟩:=a.2 p (K.ts.f (p+1) z) f;change (SC K.cr).kH (p+1) ⟨K.ts.f (p+1) z,f⟩=0;rw[QC.kZ];exact⟨k,e⟩);have c:K.ch.kH (p+1) ⟨z,hz⟩=0 :=(K.tb (p+1)).1 (j.trans (mz _).symm);rw[QC.kZ] at c;rcases c with ⟨b,i⟩;exact⟨b,i⟩
lemma p4 (a d:GS N)(S:Fs (Fin a.nV)->Fs (Fs (Fin d.nV)))(j:∀e∈a.sx,S e⊆d.sx)(g:∀e∈a.sx,∀n∈S e,∀η⊆n,η.Nonempty->η∈S e)(V:∀e∈a.sx,∀n⊆e,n.Nonempty->S n⊆S e)(W:∀e (f2:e∈a.sx),Convex J (d.Sx (S e) (j e f2) (g e f2)).cr)(c0:∀e (f2:e∈a.sx),(d.Sx (S e) (j e f2) (g e f2)).cr.Nonempty) : ∃ (F:QM a.ch d.ch),(∀p (e:a.Sp p) (n:d.Sp p),n∈(F.f p (single e 1)).support->n.1∈S e.1)/\
   (∀ (e:a.Sp 0),d.aug (F.f 0 (single e 1))=1):=by
 have q:∀e:a.Sp 0,∃n:d.Sp 0,n.1∈S e.1:=(by intro e;obtain⟨_,hx⟩:=c0 e.1 e.2.1;rcases miU2.mp hx with ⟨X,y,_⟩;obtain⟨v,hv⟩:=d.nM X (j e.1 e.2.1 y);have z:({v}:Fs (Fin d.nV))∈S e.1 :=g e.1 e.2.1 X y {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v);exact⟨⟨{v},j e.1 e.2.1 z,Finset.card_singleton v⟩,z⟩)
 let f0:a.ch.obj 0→ₗ[Q0]d.ch.obj 0 :=
  lsum Q0 fun e:a.Sp 0 =>lsr (lI:Q0→ₗ[Q0]Q0) (single (cc (q e)) 1)
 have Q:∀ (e:a.Sp 0) (n:d.Sp 0),
   n∈(f0 (single e 1)).support->n.1∈S e.1:=by
  intro e n s;simp only[f0,lSg,sra,lia,os] at s;have h7:n=cc (q e):=mSg.mp (support_single_subset s);rw[h7];exact ccs (q e)
 have U:∀e:a.Sp 0,d.aug (f0 (single e 1))=1:=(by intro e;simp[f0,aug]);have t:d.aug.comp f0=a.aug:=(by apply lHx;intro e;apply lEr;simp[f0,aug])
 have h0:∀ (l:Fs (Fin a.nV)) (o:l∈a.sx) (p:ℕ) (c:d.ch.obj p) (hc:∀n∈c.support,n.1∈S l),∃cL:(d.Sx (S l) (j l o) (g l o)).ch.obj p,
    (d.sI (j l o) (g l o)).f p cL=c:=by
  intro l o p c hc;let L:=d.Sx (S l) (j l o) (g l o)
  let cL:L.ch.obj p :=
   lsum Q0 (fun n:d.Sp p =>
    if h:n.1∈S l then
     lsr (lI:Q0→ₗ[Q0]Q0) (single (⟨n.1,h,n.2.2⟩:L.Sp p) (1:Q0))
    else 0) c
  refine⟨cL,?_⟩;have G:c=∑n∈c.support,c n•single n 1:=(by ext n;by_cases h:c n=0 <;> simp[h,fsa]);dsimp only[cL,sI]
  conv_lhs=>rw[G]
  conv_rhs=>rw[G]
  rw[mS,mS];apply fsc0;intro n s;simp only[ms,lSg,dif_pos (hc n s),sra,lia,os,lmapDomain_apply,mapDomain_single]
 have Y:∀ (p:ℕ) (R:a.ch.obj p→ₗ[Q0]d.ch.obj p),(∀ (e:a.Sp p) (n:d.Sp p),n∈(R (single e 1)).support->n.1∈S e.1)->(match p with
    | 0=>∀c,d.aug (R c)=a.aug c
    | k+1=>∀e:a.Sp (k+2),d.ch.d k (R (a.ch.d (k+1) (single e 1)))=0)->
   ∃ (r:a.ch.obj (p+1)→ₗ[Q0]d.ch.obj (p+1)),(∀ (e:a.Sp (p+1)) (n:d.Sp (p+1)),n∈(r (single e 1)).support->n.1∈S e.1)/\
    (d.ch.d p).comp r=R.comp (a.ch.d p):=by
  intro p R P u
  have h4:∀e:a.Sp (p+1),∃b:d.ch.obj (p+1),(∀n∈b.support,n.1∈S e.1)/\
    d.ch.d p b=R (a.ch.d p (single e 1)):=by
   intro e;let L:=d.Sx (S e.1) (j e.1 e.2.1) (g e.1 e.2.1);have T:∀n∈(R (a.ch.d p (single e 1))).support,n.1∈S e.1:=(by intro n s;rw[o2,mS] at s;rcases mbu.mp (sfs s) with ⟨i,_,hi⟩;rw[ms] at hi;have p0:=support_smul hi;exact V e.1 e.2.1 (a.fc e i).1 (erase_subset _ _) (a.nM _ (a.fc e i).2.1) (P (a.fc e i) n p0));obtain⟨zL,h3⟩:=h0 e.1 e.2.1 p (R (a.ch.d p (single e 1))) T;have Z:=L.chain_acyclic_of_convex (W e.1 e.2.1) (c0 e.1 e.2.1)
   have h5:∃bL:L.ch.obj (p+1),L.ch.d p bL=zL:=by
    cases p with
    | zero =>
     apply Z.1 zL
     have w:∀x:L.ch.obj 0,
       d.aug ((d.sI (j e.1 e.2.1) (g e.1 e.2.1)).f 0 x)=L.aug x:=by
      intro x;have G:x=∑η∈x.support,x η•single η 1:=(by ext η;by_cases h:x η=0 <;> simp[h,fsa]);rw[G,mS,mS,mS];apply fsc0;intro η _;simp[sI,aug]
     rw[<-w zL,h3,u (a.ch.d 0 (single e 1))];exact lcf a.a0 (single e 1)
    | succ k =>apply Z.2 k zL;have i0:Function.Injective ((d.sI (j e.1 e.2.1) (g e.1 e.2.1)).f k) :=mapDomain_injective (fun _ _ h=>se (ca (fun x:d.Sp k=>x.1) h));apply i0;rw[mz];have hc:=lcf ((d.sI (j e.1 e.2.1) (g e.1 e.2.1)).comm k) zL;simp only[lca] at hc;rw[<-hc,h3];exact u e
   rcases h5 with ⟨bL,h5⟩;let incl:=d.sI (j e.1 e.2.1) (g e.1 e.2.1);refine⟨incl.f (p+1) bL,?_,?_⟩
   . intro n s;rcases mim.mp (mds s) with ⟨i1,_,h6⟩;have h1:n.1=i1.1:=(ca val h6).symm;rw[h1];exact i1.2.1
   . have hc:=lcf (incl.comm p) bL;simp only[lca] at hc;rw[hc,h5,h3]
  let r:a.ch.obj (p+1)→ₗ[Q0]d.ch.obj (p+1) :=
   lsum Q0 fun e:a.Sp (p+1) =>lsr (lI:Q0→ₗ[Q0]Q0) (cc (h4 e))
  refine⟨r,?_,?_⟩
  . intro e n s;simp only[r,lSg,sra,lia,os] at s;exact (ccs (h4 e)).1 n s
  . apply lHx;intro e;apply lEr;simp only[lca,lsa,r,lSg,sra,lia,os];exact (ccs (h4 e)).2
 let Data:ℕ->Type:=fun p =>
  { R:a.ch.obj p→ₗ[Q0]d.ch.obj p //
    (∀ (e:a.Sp p) (n:d.Sp p),n∈(R (single e 1)).support->n.1∈S e.1)/\
    (match p with
     | 0=>∀c,d.aug (R c)=a.aug c
     | k+1=>∀e:a.Sp (k+2),d.ch.d k (R (a.ch.d (k+1) (single e 1)))=0) }
 let f1:∀p,Data p:=Nat.rec
  ⟨f0,Q,fun c=>lcf t c⟩
  (fun p dp =>
   let h:=Y p dp.1 dp.2.1 dp.2.2
   ⟨cc h,(ccs h).1,fun e=>by
    have h2:=(ccs h).2;have h1:=lcf h2 (a.ch.d (p+1) (single e 1));simp only[lca] at h1;have i2:=lcf (a.ch.d_comp_d p) (single e 1);simp only[lca,lza] at i2;rw[h1,i2,mz]⟩)
 refine ⟨{ f:=fun p=>(f1 p).1
           comm:=fun p=>(ccs (Y p (f1 p).1 (f1 p).2.1 (f1 p).2.2)).2 },
   fun p=>(f1 p).2.1,
   fun e=>U e⟩
lemma p5 (K K':GS N)(c:∀a∈K.sx,(⋃b∈K'.sx.filter (fun b=>K'.gm b⊆K.gm a),K'.gm b)=K.gm a) : ∃ (d:QM K.ch K'.ch),(∀p (a:K.Sp p) (b:K'.Sp p),b∈(d.f p (single a 1)).support->K'.gm b.1⊆K.gm a.1)/\
   (∀ (a:K.Sp 0),K'.aug (d.f 0 (single a 1))=1):=by
 let S:Fs (Fin K.nV)->Fs (Fs (Fin K'.nV)) :=
  fun a=>K'.sx.filter (fun b=>K'.gm b⊆K.gm a)
 have s:∀a∈K.sx,S a⊆K'.sx:=fun _ _=>filter_subset _ _;have r:∀a∈K.sx,∀b∈S a,∀t⊆b,t.Nonempty->t∈S a:=(by intro a _ b j t n o;rcases mfl.mp j with ⟨f,e⟩;exact mfl.mpr ⟨K'.dC b f t n o,(convexHull_mono (image_mono (coe_subset.mpr n))).trans e⟩);have q:∀a∈K.sx,∀b⊆a,b.Nonempty->S b⊆S a:=(by intro a _ b j _ t n;rcases mfl.mp n with ⟨h,g⟩;exact mfl.mpr ⟨h,g.trans (convexHull_mono (image_mono (coe_subset.mpr j)))⟩)
 obtain⟨F,i,k⟩:=p4 K K' S s r q (fun a l=>by
   change Convex J (⋃b∈S a,K'.gm b);rw[c a l];exact convex_convexHull J _)
  (fun a l=>by
   change (⋃b∈S a,K'.gm b).Nonempty;rw[c a l];obtain⟨v,u⟩:=K.nM a l;exact⟨K.pos v,sch J _ ⟨v,u,rfl⟩⟩)
 exact⟨F,fun p a b j=>(mfl.mp (i p a b j)).2,k⟩
lemma p6 (K:GS N){X:Set (Fin N->J)}(u s:QM K.ch (SC X))(C:Fs (Fin K.nV)->Set (Fin N->J))(k:∀a∈K.sx,C a⊆X)(q:∀a∈K.sx,Convex J (C a))(T:∀a∈K.sx,(C a).Nonempty)(P:∀a∈K.sx,∀d⊆a,d.Nonempty->C d⊆C a)(n:∀p (a:K.Sp p) d,d∈(u.f p (single a 1)).support->∀t,(d t).val∈C a.1)(l:∀p (a:K.Sp p) d,d∈(s.f p (single a 1)).support->∀t,(d t).val∈C a.1)(Y:∀a:K.Sp 0,o9 X (u.f 0 (single a 1))=o9 X (s.f 0 (single a 1))) :
  Ne0 (QH u s):=by
 have R:∀ (e:Fs (Fin K.nV)) (o:e∈K.sx) (p:ℕ) (c:(SC X).obj p) (hc:∀d∈c.support,∀t,(d t).val∈C e),∃cC:(SC (C e)).obj p,(SC.m (⟨fun x=>⟨x.val,k e o x.property⟩,
     cs1 _⟩:C(C e,X))).f p cC=c:=by
  intro e o p c hc;let iC:C(C e,X):=⟨fun x=>⟨x.val,k e o x.property⟩,cs1 _⟩
  let cC:(SC (C e)).obj p :=
   lsum Q0 (fun d:C(Sd p,X) =>
    if h:∀t,(d t).val∈C e then
     lsr (lI:Q0→ₗ[Q0]Q0) (single (⟨fun t=>⟨(d t).val,h t⟩,(cc1 d.continuous).subtype_mk _⟩:C(Sd p,C e)) (1:Q0))
    else 0) c
  refine⟨cC,?_⟩;have w:c=∑d∈c.support,c d•single d 1:=(by ext d;by_cases h:c d=0 <;> simp[h,fsa]);dsimp only[cC]
  conv_lhs=>rw[w]
  conv_rhs=>rw[w]
  rw[mS,mS];apply fsc0;intro d f;simp only[ms,lSg,dif_pos (hc d f),sra,lia,os];congr 1;rw[SC.ms0];congr 1
 have U:∀a:K.Sp 0,∃b:(SC X).obj 1,(∀d∈b.support,∀t,(d t).val∈C a.1)/\
   (SC X).d 0 b=u.f 0 (single a 1)-s.f 0 (single a 1):=by
  intro a;let iC:C(C a.1,X):=⟨fun x=>⟨x.val,k a.1 a.2.1 x.property⟩,cs1 _⟩
  have r:∀d∈(u.f 0 (single a 1)-s.f 0 (single a 1)).support,
    ∀t,(d t).val∈C a.1:=by
   intro d f t;rcases Finset.mem_union.mp (Finsupp.support_sub f) with h1 | h2
   . exact n 0 a d h1 t
   . exact l 0 a d h2 t
  obtain⟨zC,V⟩:=R a.1 a.2.1 0 _ r;have h6:o9 (C a.1) zC=0:=(by have W:∀x:(SC (C a.1)).obj 0,o9 X ((SC.m iC).f 0 x)=o9 (C a.1) x:=(by intro x;have w:x=∑Z∈x.support,x Z•single Z 1:=(by ext Z;by_cases h:x Z=0 <;> simp[h,fsa]);rw[w,mS,mS,mS];apply fsc0;intro Z _;rw[ms,ms,ms,SC.ms0];simp[o9]);rw[<-W zC,V,mB,Y a,sS]);obtain⟨bC,f2⟩:=(p3 (q a.1 a.2.1) (T a.1 a.2.1)).1 zC h6;refine⟨(SC.m iC).f 1 bC,?_,?_⟩
  . intro d f t;rcases mim.mp (mds f) with ⟨Z,_,rfl⟩;exact (Z t).property
  . have hc:=lcf ((SC.m iC).comm 0) bC;simp only[lca] at hc;rw[hc,f2,V]
 let s0:K.ch.obj 0→ₗ[Q0](SC X).obj 1 :=
  lsum Q0 fun a:K.Sp 0 =>lsr (lI:Q0→ₗ[Q0]Q0) (cc (U a))
 have F:∀ (a:K.Sp 0) d,d∈(s0 (single a 1)).support->∀t,(d t).val∈C a.1:=(by intro a d f t;simp only[s0,lSg,sra,lia,os] at f;exact (ccs (U a)).1 d f t);have v:((SC X).d 0).comp s0=u.f 0-s.f 0:=(by apply lHx;intro a;apply lEr;simp only[lca,LinearMap.sub_apply,lsa,s0,lSg,sra,lia,os];exact (ccs (U a)).2)
 have Q:∀ (p:ℕ) (sp:K.ch.obj p→ₗ[Q0](SC X).obj (p+1)),(∀ (a:K.Sp p) d,d∈(sp (single a 1)).support->∀t,(d t).val∈C a.1)->((SC X).d p).comp (u.f (p+1)-s.f (p+1)-sp.comp (K.ch.d p))=0->∃j:K.ch.obj (p+1)→ₗ[Q0](SC X).obj (p+2),(∀ (a:K.Sp (p+1)) d,d∈(j (single a 1)).support->∀t,(d t).val∈C a.1)/\
    ((SC X).d (p+1)).comp j=u.f (p+1)-s.f (p+1)-sp.comp (K.ch.d p):=by
  intro p sp z h5
  have f1:∀a:K.Sp (p+1),∃b:(SC X).obj (p+2),(∀d∈b.support,∀t,(d t).val∈C a.1)/\(SC X).d (p+1) b =
     (u.f (p+1)-s.f (p+1)-sp.comp (K.ch.d p)) (single a 1):=by
   intro a;let iC:C(C a.1,X):=⟨fun x=>⟨x.val,k a.1 a.2.1 x.property⟩,cs1 _⟩;let f0:=(u.f (p+1)-s.f (p+1)-sp.comp (K.ch.d p)) (single a 1)
   have r:∀d∈f0.support,∀t,(d t).val∈C a.1:=by
    intro d f t;dsimp only[f0] at f;simp only[LinearMap.sub_apply,lca] at f;rcases Finset.mem_union.mp (Finsupp.support_sub f) with i0 | h3
    . rcases Finset.mem_union.mp (Finsupp.support_sub i0) with h1 | h2
      . exact n (p+1) a d h1 t
      . exact l (p+1) a d h2 t
    . rw[o2,mS] at h3;rcases mbu.mp (sfs h3) with ⟨i,_,hi⟩;rw[ms] at hi;have h0:=z (K.fc a i) d (support_smul hi) t;exact P a.1 a.2.1 (K.fc a i).1 (erase_subset _ _) (K.nM _ (K.fc a i).2.1) h0
   obtain⟨zC,V⟩:=R a.1 a.2.1 (p+1) f0 r
   have L:(SC (C a.1)).d p zC=0:=by
    have h4:Function.Injective ((SC.m iC).f p) :=mapDomain_injective (fun i2 i1 h=>by
      apply ContinuousMap.ext;intro t;apply se;exact ca (fun y:X=>y.val) (ca (fun g:C(Sd p,X)=>g t) h))
    apply h4;rw[mz];have hc:=lcf ((SC.m iC).comm p) zC;simp only[lca] at hc;rw[<-hc,V];exact lcf h5 (single a 1)
   obtain⟨bC,f2⟩:=(p3 (q a.1 a.2.1) (T a.1 a.2.1)).2 p zC L;refine⟨(SC.m iC).f (p+2) bC,?_,?_⟩
   . intro d f t;rcases mim.mp (mds f) with ⟨Z,_,rfl⟩;exact (Z t).property
   . have hc:=lcf ((SC.m iC).comm (p+1)) bC;simp only[lca] at hc;rw[hc,f2,V]
  let j:K.ch.obj (p+1)→ₗ[Q0](SC X).obj (p+2) :=
   lsum Q0 fun a:K.Sp (p+1) =>lsr (lI:Q0→ₗ[Q0]Q0) (cc (f1 a))
  refine⟨j,?_,?_⟩
  . intro a d f t;simp only[j,lSg,sra,lia,os] at f;exact (ccs (f1 a)).1 d f t
  . apply lHx;intro a;apply lEr;simp only[lca,lsa,j,lSg,sra,lia,os];exact (ccs (f1 a)).2
 let Data:ℕ->Type:=fun p =>
  { sp:K.ch.obj p→ₗ[Q0](SC X).obj (p+1) //
    (∀ (a:K.Sp p) d,d∈(sp (single a 1)).support->∀t,(d t).val∈C a.1)/\
    ((SC X).d p).comp (u.f (p+1)-s.f (p+1)-sp.comp (K.ch.d p))=0 }
 have c0:((SC X).d 0).comp (u.f 1-s.f 1-s0.comp (K.ch.d 0))=0:=(by apply lEx;intro x;simp only[lca,LinearMap.sub_apply,lza,mB];have h1:=lcf (u.comm 0) x;have h2:=lcf (s.comm 0) x;have h3:=lcf v (K.ch.d 0 x);simp only[lca,LinearMap.sub_apply] at h1 h2 h3;rw[h1,h2,h3];abel)
 let G:∀p,Data p:=Nat.rec
  ⟨s0,F,c0⟩
  (fun p dp =>
   let h:=Q p dp.1 dp.2.1 dp.2.2
   ⟨cc h,(ccs h).1,by
    apply lEx;intro x;simp only[lca,LinearMap.sub_apply,lza,mB];have h1:=lcf (u.comm (p+1)) x;have h2:=lcf (s.comm (p+1)) x;have h3:=lcf (ccs h).2 (K.ch.d (p+1) x);have h7:=lcf (K.ch.d_comp_d p) x;simp only[lca,LinearMap.sub_apply,lza] at h1 h2 h3 h7;rw[h1,h2,h3,h7,mz,sZ];abel⟩)
 refine ⟨{ h:=fun p=>(G p).1
           comm_zero:=fun x=>lcf v x
           comm_succ:=fun p x=>by
             have h:=(ccs (Q p (G p).1 (G p).2.1 (G p).2.2)).2;have hx:=lcf h x;simp only[lca,LinearMap.add_apply,LinearMap.sub_apply] at hx ⊢;change (SC X).d (p+1) ((G (p+1)).1 x)+(G p).1 (K.ch.d p x) =u.f (p+1) x-s.f (p+1) x;rw[hx];abel }⟩
structure SM {N:ℕ} (K' K:GS N) where
 tV:Fin K'.nV->Fin K.nV
 maps_simp:∀σ∈K'.sx,σ.image tV∈K.sx
namespace SM
variable {N:ℕ} {K' K:GS N} (φ:SM K' K)
lemma exists_chainMap (k:SM K' K) : ∃ (F:QM K'.ch K.ch),(∀p (a:K'.Sp p) (f:K.Sp p),f∈(F.f p (single a 1)).support->f.1⊆a.1.image k.tV)/\
   (∀ (a:K'.Sp 0),K.aug (F.f 0 (single a 1))=1):=by
 let S:Fs (Fin K'.nV)->Fs (Fs (Fin K.nV)) :=
  fun a=>(a.image k.tV).powerset.erase ∅
 have o:∀a∈K'.sx,S a⊆K.sx:=(by intro a c f e;rcases mer.mp e with ⟨l,b⟩;exact K.dC (a.image k.tV) (k.maps_simp a c) f (mem_powerset.mp b) (Finset.nonempty_iff_ne_empty.mpr l));have j:∀a∈K'.sx,∀f∈S a,∀w⊆f,w.Nonempty->w∈S a:=(by intro a _ f e w s d;rcases mer.mp e with ⟨_,b⟩;exact mer.mpr ⟨Finset.nonempty_iff_ne_empty.mp d,mem_powerset.mpr (s.trans (mem_powerset.mp b))⟩);have r:∀a∈K'.sx,∀f⊆a,f.Nonempty->S f⊆S a:=(by intro a _ f e _ w s;rcases mer.mp s with ⟨d,h⟩;exact mer.mpr ⟨d,mem_powerset.mpr ((mem_powerset.mp h).trans (fisi e))⟩)
 have q:∀a (c:a∈K'.sx),
   (K.Sx (S a) (o a c) (j a c)).cr=K.gm (a.image k.tV):=by
  intro a c;apply Set.Subset.antisymm
  . rintro x y;rcases miU2.mp y with ⟨f,e,t⟩;have g:f⊆a.image k.tV:=mem_powerset.mp (mer.mp e).2;exact convexHull_mono (image_mono (coe_subset.mpr g)) t
  . intro x y;have v:a.image k.tV∈S a :=mer.mpr ⟨Finset.nonempty_iff_ne_empty.mp ((K'.nM a c).image _),mem_powerset.mpr (Finset.Subset.refl _)⟩;exact miU2.mpr ⟨a.image k.tV,v,y⟩
 obtain⟨F,i,n⟩:=p4 K' K S o j r (fun a c=>by rw[q a c];exact convex_convexHull J _) (fun a c=>by
   rw[q a c];obtain⟨u,hu⟩:=K'.nM a c;exact⟨K.pos (k.tV u),sch J _ ⟨k.tV u,miom _ hu,rfl⟩⟩)
 exact⟨F,fun p a f e=>mem_powerset.mp (mer.mp (i p a f e)).2,n⟩
lemma p7 (K':GS N){a:Fs (Fin K'.nV)}(l:a∈K'.sx){x:Fin N->J}(v:x∈K'.gm a) : ∃! w:Fin K'.nV->J,(∀u,u∉a->w u=0)/\(∀u∈a,0<=w u)/\(∑u∈a,w u=1)/\
   (∑u∈a,w u•K'.pos u=x):=by
 have n:0 < a.card:=card_pos.mpr (K'.nM a l);obtain⟨p,hp⟩:∃p,a.card=p+1:=Nat.exists_eq_succ_of_ne_zero n.ne';let c:K'.Sp p:=⟨a,l,hp⟩;have q:x∈sRg (fun t:Sd p=>(K'.aS c t).val):=(by rw[K'.aR c];exact v);rcases q with ⟨t,ht⟩
 let e:Fin (p+1)≃a :=
  Equiv.ofBijective (fun j=>⟨K'.vt c j,K'.vE c j⟩) ((fbic _).mpr ⟨fun s r y=>(K'.vM c).injective (ca val y),
     by rw[ccf,card_coe,hp]⟩)
 let b:Fin K'.nV->J:=fun u=>if hu:u∈a then t.val (e.symm ⟨u,hu⟩) else 0;refine⟨b,⟨fun u hu=>dif_neg hu,fun u hu=>by dsimp only[b];rw[dif_pos hu];exact t.property.1 _,?_,?_⟩,?_⟩
 . calc ∑u∈a,b u
     = ∑u:a,t.val (e.symm u):=by rw[<-sum_attach];apply fsc0;intro u _;exact dif_pos u.2
    _=∑j:Fin (p+1),t.val j:=sum_comp e.symm (fun j=>t.val j)
    _=1:=t.property.2
 . calc ∑u∈a,b u•K'.pos u
     = ∑u:a,t.val (e.symm u)•K'.pos u.1:=by rw[<-sum_attach];apply fsc0;intro u _;dsimp only[b];rw[dif_pos u.2]
    _=∑j:Fin (p+1),t.val j•K'.pos (K'.vt c j):=by refine (sum_comp e (fun u:a=>t.val (e.symm u)•K'.pos u.1)).symm.trans ?_;apply fsc0;intro j _;rw[e.symm_apply_apply];rfl
    _=x:=ht
 . rintro w ⟨g,o,f,d⟩
   have k:∑u:a,(w u.1-b u.1)=0:=by
    rw[sSd,sum_coe_sort a w,sum_coe_sort a b,f]
    have F:∑u∈a,b u=1:=by
     calc ∑u∈a,b u=∑u:a,t.val (e.symm u):=by
           rw[<-sum_attach];apply fsc0;intro u _;exact dif_pos u.2
       _=∑j:Fin (p+1),t.val j:=sum_comp e.symm (fun j=>t.val j)
       _=1:=t.property.2
    rw[F,sS]
   have i:∑u:a,(w u.1-b u.1)•K'.pos u.1=0:=by
    simp only[sub_smul,sSd];rw[sum_coe_sort a (fun u=>w u•K'.pos u),sum_coe_sort a (fun u=>b u•K'.pos u),d]
    have z:∑u∈a,b u•K'.pos u=x:=by
     calc ∑u∈a,b u•K'.pos u
         = ∑u:a,t.val (e.symm u)•K'.pos u.1:=by rw[<-sum_attach];apply fsc0;intro u _;dsimp only[b];rw[dif_pos u.2]
       _=∑j:Fin (p+1),t.val j•K'.pos (K'.vt c j):=by refine (sum_comp e (fun u:a=>t.val (e.symm u)•K'.pos u.1)).symm.trans ?_;apply fsc0;intro j _;rw[e.symm_apply_apply];rfl
       _=x:=ht
    rw[z,sS]
   have h:=affineIndependent_iff.mp (K'.aI a l) univ (fun u:a=>w u.1-b u.1) k i;funext u
   by_cases hu:u∈a
   . exact sub_eq_zero.mp (h ⟨u,hu⟩ (mu _))
   . dsimp only[b];rw[g u hu,dif_neg hu]
def rl (Y:SM K' K):C(K'.cr,K.cr):=by
 have T:∀ (x:Fin N->J) (b c:Fs (Fin K'.nV)) (i:b∈K'.sx) (Q:c∈K'.sx) (l:x∈K'.gm b) (y:x∈K'.gm c) (q f:Fin K'.nV->J),(∀u,u∉b->q u=0)->(∀u∈b,0<=q u)->(∑u∈b,q u=1)->(∑u∈b,q u•K'.pos u=x)->(∀u,u∉c->f u=0)->(∀u∈c,0<=f u)->(∑u∈c,f u=1)->(∑u∈c,f u•K'.pos u=x)->
   ∑u∈b,q u•K.pos (Y.tV u)=∑u∈c,f u•K.pos (Y.tV u):=by
  intro x b c i Q l y q f v0 w0 u1 u0 r2 t0 i0 h7;have h2:x∈K'.gm (b∩c):=(by have Z:x∈K'.gm b∩K'.gm c:=⟨l,y⟩;dsimp only[gm] at Z ⊢;rw[K'.iF b i c Q] at Z;exact Z)
  have h6:(b∩c).Nonempty:=by
   by_contra h
   rw[not_nonempty_iff_eq_empty] at h;simp[gm,h] at h2
  have h4:b∩c∈K'.sx:=K'.dC b i (b∩c) Finset.inter_subset_left h6;obtain⟨w,⟨G,r0,p2,p1⟩,_⟩:=p7 K' h4 h2
  have f1:w=q:=by
   apply (p7 K' i l).unique
   . refine⟨fun u hu=>G u (fun h=>hu (mem_inter.mp h).1),
      fun u hu=>by by_cases h:u∈b∩c;exact r0 u h;rw[G u h],
      ?_,?_⟩
     . rw[<-sum_subset Finset.inter_subset_left (fun u _ hu=>G u hu)];exact p2
     . rw[<-sum_subset Finset.inter_subset_left (fun u _ hu=>by rw[G u hu,zs])];exact p1
   . exact⟨v0,w0,u1,u0⟩
  have f0:w=f:=by
   apply (p7 K' Q y).unique
   . refine⟨fun u hu=>G u (fun h=>hu (mem_inter.mp h).2),
      fun u hu=>by by_cases h:u∈b∩c;exact r0 u h;rw[G u h],
      ?_,?_⟩
     . rw[<-sum_subset Finset.inter_subset_right (fun u _ hu=>G u hu)];exact p2
     . rw[<-sum_subset Finset.inter_subset_right (fun u _ hu=>by rw[G u hu,zs])];exact p1
   . exact⟨r2,t0,i0,h7⟩
  subst f1;rw[<-f0]
  calc ∑u∈b,w u•K.pos (Y.tV u)
      = ∑u∈b∩c,w u•K.pos (Y.tV u) :=(sum_subset Finset.inter_subset_left (fun u _ hu=>by rw[G u hu,zs])).symm
    _=∑u∈c,w u•K.pos (Y.tV u) :=
        sum_subset Finset.inter_subset_right (fun u _ hu=>by rw[G u hu,zs])
 let g:(x:K'.cr)->K.cr:=fun x =>
  let o:=miU2.mp x.property;let d:=cc o;let L:=ccs o;let X:d∈K'.sx:=cc L;let i1:x.val∈K'.gm d:=ccs L;let hw:=p7 K' X i1;let w:=cc hw;have V:=(ccs hw).1
  ⟨∑u∈d,w u•K.pos (Y.tV u),miU2.mpr ⟨d.image Y.tV,Y.maps_simp d X,(convex_convexHull J _).sum_mem (fun u hu=>V.2.1 u hu) V.2.2.1 (fun u hu=>sch J _ ⟨Y.tV u,miom _ hu,rfl⟩)⟩⟩
 have r:∀ {p:ℕ} (d:K'.Sp p) (t:Sd p),
   (g (K'.aS d t)).val=∑j:Fin (p+1),t.val j•K.pos (Y.tV (K'.vt d j)):=by
  intro p d t;dsimp only[g];set o:=miU2.mp (K'.aS d t).property;set b:=cc o;set n:=ccs o;set i:b∈K'.sx:=cc n;set l:(K'.aS d t).val∈K'.gm b:=ccs n;set q:=cc (p7 K' i l);have R:=(ccs (p7 K' i l)).1;have y:(K'.aS d t).val∈K'.gm d.1:=(by rw[<-K'.aR d];exact mem_range_self t)
  let e:Fin (p+1)≃d.1 :=
   Equiv.ofBijective (fun j=>⟨K'.vt d j,K'.vE d j⟩) ((fbic _).mpr ⟨fun y0 x9 hj=>(K'.vM d).injective (ca val hj),
      by rw[ccf,card_coe,d.2.2]⟩)
  let f:Fin K'.nV->J:=fun u=>if hu:u∈d.1 then t.val (e.symm ⟨u,hu⟩) else 0
  have i0:∑u∈d.1,f u=1:=by
   calc ∑u∈d.1,f u=∑u:d.1,t.val (e.symm u):=by
         rw[<-sum_attach];apply fsc0;intro u _;exact dif_pos u.2
     _=∑j:Fin (p+1),t.val j:=sum_comp e.symm (fun j=>t.val j)
     _=1:=t.property.2
  have h7:∑u∈d.1,f u•K'.pos u=(K'.aS d t).val:=by
   calc ∑u∈d.1,f u•K'.pos u=∑u:d.1,t.val (e.symm u)•K'.pos u.1:=by
         rw[<-sum_attach];apply fsc0;intro u _;dsimp only[f];rw[dif_pos u.2]
     _=∑j:Fin (p+1),t.val j•K'.pos (K'.vt d j):=by refine (sum_comp e (fun u:d.1=>t.val (e.symm u)•K'.pos u.1)).symm.trans ?_;apply fsc0;intro j _;rw[e.symm_apply_apply];rfl
     _=(K'.aS d t).val:=rfl
  have c0:=T (K'.aS d t).val b d.1 i d.2.1 l y q f
   R.1 R.2.1 R.2.2.1 R.2.2.2
   (fun u hu=>dif_neg hu) (fun u hu=>by dsimp only[f];rw[dif_pos hu];exact t.property.1 _) i0 h7
  rw[c0]
  calc ∑u∈d.1,f u•K.pos (Y.tV u)
      = ∑u:d.1,t.val (e.symm u)•K.pos (Y.tV u.1):=by rw[<-sum_attach];apply fsc0;intro u _;dsimp only[f];rw[dif_pos u.2]
    _=∑j:Fin (p+1),t.val j•K.pos (Y.tV (K'.vt d j)):=by refine (sum_comp e (fun u:d.1=>t.val (e.symm u)•K.pos (Y.tV u.1))).symm.trans ?_;apply fsc0;intro j _;rw[e.symm_apply_apply];rfl
 have v:∀d∈K'.sx,
   ContinuousOn g {x:K'.cr|x.val∈K'.gm d}:=by
  intro d X;have i2:0 < d.card:=card_pos.mpr (K'.nM d X);obtain⟨p,hp⟩:∃p,d.card=p+1:=Nat.exists_eq_succ_of_ne_zero i2.ne';let k:K'.Sp p:=⟨d,X,hp⟩;have h3:CompactSpace (Sd p):=(by change CompactSpace (stdSimplex J (Fin (p+1)));exact ick.mp (isCompact_stdSimplex J (Fin (p+1))));have p0:Topology.IsClosedEmbedding (K'.aS k) :=(K'.aS k).continuous.isClosedEmbedding (K'.aJ k)
  have W:sRg (K'.aS k)={x:K'.cr|x.val∈K'.gm d}:=by
   ext x;constructor
   . rintro⟨t,rfl⟩;rw[<-K'.aR k];exact mem_range_self t
   . intro hx;have r1:x.val∈sRg (fun t=>(K'.aS k t).val):=(by rw[K'.aR k];exact hx);rcases r1 with ⟨t,ht⟩;exact⟨t,se ht⟩
  rw[<-W,continuousOn_iff_continuous_domRestrict]
  let z:Sd p≃sRg (K'.aS k) :=
   Equiv.ofInjective (K'.aS k) (K'.aJ k)
  have P:Continuous z.symm :=p0.isEmbedding.continuous_iff.mpr (by have c0:(K'.aS k)∘z.symm=val:=(by funext x;exact ca val (z.apply_symm_apply x));rw[c0];exact csv)
  have U:Continuous (fun t:Sd p=>g (K'.aS k t)):=by
   refine csm ?_ _
   have c0:(fun t:Sd p=>(g (K'.aS k t)).val) =fun t=>∑j:Fin (p+1),t.val j•K.pos (Y.tV (K'.vt k j)) :=
    funext fun t=>r k t
   rw[c0];exact continuous_finsetSum _ fun j _ =>((continuous_apply j).comp csv).smul cc0
  refine (U.comp P).congr fun x=>?_;change g (K'.aS k (z.symm x))=g x.val;congr 1;exact ca val (z.apply_symm_apply x)
 have F:∀ (s:Fs (Fs (Fin K'.nV))),s⊆K'.sx->
   ContinuousOn g (⋃d∈s,{x:K'.cr|x.val∈K'.gm d}):=by
  intro s
  induction s using induction_on with
  | empty=>intro _;simp[continuousOn_empty]
  | insert a s ha ih =>
   intro hs;have h1:a∈K'.sx:=hs (mem_insert_self a s);have h0:s⊆K'.sx:=fun d X=>hs (mem_insert_of_mem X)
   have f2:(⋃d∈insert a s,{x:K'.cr|x.val∈K'.gm d}) =
     {x:K'.cr|x.val∈K'.gm a}∪(⋃d∈s,{x:K'.cr|x.val∈K'.gm d}):=by
    ext x;simp
   rw[f2];apply ContinuousOn.union_of_isClosed (v a h1) (ih h0)
   . exact (K'.isClosed_geom a).preimage csv
   . have:(⋃d∈s,{x:K'.cr|x.val∈K'.gm d}) =
       ⋃d:s,{x:K'.cr|x.val∈K'.gm d.1}:=by ext x;simp
     rw[this];exact isClosed_iUnion_of_finite fun d=>(K'.isClosed_geom d.1).preimage csv
 have h5:(⋃d∈K'.sx,{x:K'.cr|x.val∈K'.gm d})=Set.univ:=(by ext x;simp only[miU,mOp,smu,iff_true];exact miU2.mp x.property);exact⟨g,continuousOn_univ.mp (h5 ▸ F K'.sx (Finset.Subset.refl _))⟩
lemma realize_mem_geom (F:SM K' K){f:Fs (Fin K'.nV)}(s:f∈K'.sx)(x:K'.cr)(Q:x.val∈K'.gm f) :
  (F.rl x).val∈K.gm (f.image F.tV):=by
 have v:0 < f.card:=card_pos.mpr (K'.nM f s);obtain⟨p,hp⟩:∃p,f.card=p+1:=Nat.exists_eq_succ_of_ne_zero v.ne';let e:K'.Sp p:=⟨f,s,hp⟩;have L:x.val∈sRg (fun t:Sd p=>(K'.aS e t).val):=(by rw[K'.aR e];exact Q);rcases L with ⟨t,ht⟩;have G:x=K'.aS e t:=se ht.symm;subst G;dsimp only[rl,ContinuousMap.coe_mk];set g:=miU2.mp (K'.aS e t).property;set a:=cc g;set b:=ccs g;set c:a∈K'.sx:=cc b;set d:(K'.aS e t).val∈K'.gm a:=ccs b;set l:=cc (p7 K' c d);have q:=(ccs (p7 K' c d)).1;have n:(K'.aS e t).val∈K'.gm (a∩f):=(by have i:(K'.aS e t).val∈K'.gm a∩K'.gm f:=⟨d,Q⟩;dsimp only[gm] at i ⊢;rw[K'.iF a c f s] at i;exact i);have r:(a∩f).Nonempty:=(by by_contra h;rw[not_nonempty_iff_eq_empty] at h;simp[gm,h] at n);have o:a∩f∈K'.sx:=K'.dC a c (a∩f) Finset.inter_subset_left r;obtain⟨w,⟨j,z,y,P⟩,_⟩:=p7 K' o n
 have k:w=l:=by
  apply (p7 K' c d).unique
  . refine⟨fun u hu=>j u (fun h=>hu (mem_inter.mp h).1),
     fun u hu=>by by_cases h:u∈a∩f;exact z u h;rw[j u h],
     by rw[<-sum_subset Finset.inter_subset_left (fun u _ hu=>j u hu)];exact y,
     by rw[<-sum_subset Finset.inter_subset_left (fun u _ hu=>by rw[j u hu,zs])];exact P⟩
  . exact q
 change ∑u∈a,l u•K.pos (F.tV u)∈K.gm (f.image F.tV);rw[<-k,<-sum_subset Finset.inter_subset_left (fun u _ hu=>by rw[j u hu,zs])];exact (convex_convexHull J _).sum_mem (fun u hu=>z u hu) y (fun u hu=>sch J _ ⟨F.tV u,miom _ (mem_inter.mp hu).2,rfl⟩)
end SM
def oS (K:GS N)(v:Fin K.nV):Set K.cr :=(⋃a∈K.sx.filter (fun a=>v∉a),{x:K.cr|x.val∈K.gm a})ᶜ
lemma isOpen_openStar (K:GS N)(v:Fin K.nV):iO (K.oS v):=by
 rw[oS];apply isOpen_compl_iff.mpr
 have:(⋃a∈K.sx.filter (fun a=>v∉a),{x:K.cr|x.val∈K.gm a}) =
   ⋃a:K.sx.filter (fun a=>v∉a),{x:K.cr|x.val∈K.gm a.1}:=by
  ext x;simp
 rw[this];exact isClosed_iUnion_of_finite fun a=>(K.isClosed_geom a.1).preimage csv
lemma eM (K:GS N)(x:K.cr) : ∃b:Fs (Fin K.nV),b∈K.sx/\x.val∈K.gm b/\
   ∀e∈K.sx,x.val∈K.gm e->b⊆e:=by
 let Sx:Fs (Fs (Fin K.nV)):=K.sx.filter (fun b=>x.val∈K.gm b);have q:Sx.Nonempty:=(by rcases miU2.mp x.property with ⟨b,p,c⟩;exact⟨b,mfl.mpr ⟨p,c⟩⟩);obtain⟨b,g,f⟩:=Finset.exists_min_image Sx Finset.card q;rcases mfl.mp g with ⟨a,c⟩;refine⟨b,a,c,fun e o n=>?_⟩;have k:x.val∈K.gm (b∩e):=(by have j:x.val∈K.gm b∩K.gm e:=⟨c,n⟩;dsimp only[gm] at j ⊢;rw[K.iF b a e o] at j;exact j);have l:(b∩e).Nonempty:=(by by_contra h;rw[not_nonempty_iff_eq_empty] at h;simp[gm,h] at k);have i:b∩e∈Sx :=mfl.mpr ⟨K.dC b a (b∩e) Finset.inter_subset_left l,k⟩;have d:b.card<=(b∩e).card:=f (b∩e) i;have r:b∩e=b:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left d;exact r ▸ Finset.inter_subset_right
lemma mW (K:GS N)(v:Fin K.nV)(x:K.cr) :
  x∈K.oS v<->∀c∈K.sx,x.val∈K.gm c->v∈c:=by
 simp only[oS,mCp,miU,mfl,mOp];push Not;constructor
 . intro h c b a;by_contra d;exact h c ⟨b,d⟩ a
 . intro h c ⟨b,d⟩ a;exact d (h c b a)
lemma iUnion_openStar (K:GS N):⋃v:Fin K.nV,K.oS v=Set.univ:=by ext x;simp only[miU,smu,iff_true];obtain⟨g,d,e,b⟩:=K.eM x;obtain⟨v,h⟩:=K.nM g d;refine⟨v,(K.mW v x).mpr fun f c a=>b f c a h⟩
lemma p8 (K K':GS N)(g:C(K'.cr,K.cr))(U:J)(T:0 < U)(Q:∀x:K'.cr,∃v:Fin K.nV,∀y:K'.cr,dist x.val y.val < U->g y∈K.oS v)(z:∀a∈K'.sx,∀x∈K'.gm a,∀y∈K'.gm a,dist x y < U/2)(d:Ne0 (Fin K.nV)) : ∃ (n:SM K' K),Ne0 (Ht0 n.rl g)/\(∀a∈K'.sx,∀u∈a,∀ (x:K'.cr),x.val∈K'.gm a->
    g x∈K.oS (n.tV u)):=by
 have e:∀u:Fin K'.nV,∃v:Fin K.nV,
   ∀a∈K'.sx,u∈a->∀x:K'.cr,x.val∈K'.gm a->g x∈K.oS v:=by
  intro u
  by_cases hu:∃a∈K'.sx,u∈a
  . rcases hu with ⟨w,o,c⟩;have h:K'.pos u∈K'.cr :=miU2.mpr ⟨w,o,sch J _ ⟨u,c,rfl⟩⟩;obtain⟨v,R⟩:=Q ⟨K'.pos u,h⟩;refine⟨v,fun a b j x V=>R x ?_⟩;have p:K'.pos u∈K'.gm a:=sch J _ ⟨u,j,rfl⟩;exact lt_trans (z a b (K'.pos u) p x.val V) (half_lt_self T)
  . obtain⟨G⟩:=d;exact⟨G,fun a b j=>(hu ⟨a,b,j⟩).elim⟩
 let tV:Fin K'.nV->Fin K.nV:=fun u=>cc (e u);have f:∀a∈K'.sx,∀u∈a,∀x:K'.cr,x.val∈K'.gm a->g x∈K.oS (tV u):=fun a b u hu x V =>ccs (e u) a b hu x V;have F:∀a∈K'.sx,a.image tV∈K.sx:=(by intro a b;obtain⟨i,c⟩:=K'.nM a b;let x0:K'.cr:=⟨K'.pos i,miU2.mpr ⟨a,b,sch J _ ⟨i,c,rfl⟩⟩⟩;obtain⟨t,l,q,W⟩:=K.eM (g x0);have k:a.image tV⊆t:=(by intro v R;rcases mim.mp R with ⟨u,hu,rfl⟩;exact (K.mW (tV u) (g x0)).mp (f a b u hu x0 (sch J _ ⟨i,c,rfl⟩)) t l q);exact K.dC t l (a.image tV) k ((K'.nM a b).image _));let n:SM K' K:=⟨tV,F⟩
 have P:∀ (s:uI) (x:K'.cr),
   (1-(s:J))•(n.rl x).val+(s:J)•(g x).val∈K.cr:=by
  intro s x;rcases miU2.mp x.property with ⟨a,b,r⟩;obtain⟨t,l,q,_⟩:=K.eM (g x);have k:a.image tV⊆t:=(by intro v R;rcases mim.mp R with ⟨u,hu,rfl⟩;exact (K.mW (tV u) (g x)).mp (f a b u hu x r) t l q);have L:(n.rl x).val∈K.gm t :=convexHull_mono (image_mono (coe_subset.mpr k)) (n.realize_mem_geom b x r);exact miU2.mpr ⟨t,l,convex_convexHull J _ L q (sub_nonneg.mpr s.property.2) s.property.1 (by ring)⟩
 refine⟨n,⟨{
  toFun:=fun sx=>⟨(1-(sx.1:J))•(n.rl sx.2).val+(sx.1:J)•(g sx.2).val,P sx.1 sx.2⟩
  continuous_toFun:=by refine csm ?_ _;have hs:Continuous (fun sx:uI×K'.cr=>(sx.1:J)) :=cc1 cf1;have Y:Continuous (fun sx:uI×K'.cr=>(n.rl sx.2).val) :=cc1 (n.rl.continuous.comp cf2);have X:Continuous (fun sx:uI×K'.cr=>(g sx.2).val) :=cc1 (g.continuous.comp cf2);exact ((cc0.sub hs).smul Y).add (hs.smul X)
  map_zero_left:=fun x=>by apply se;simp
  map_one_left:=fun x=>by apply se;simp }⟩,f⟩
end GS
open GS
def gC {N:ℕ}(h:J)(z:Fin N->ℤ):Set (Fin N->J) :={x|∀k,h*(z k:J)<=x k/\x k<=h*((z k:J)+1)}
def p9 {N:ℕ}(y:Fin N->J)(t:J):Fin N->ℤ :=fun k=>Int.ceil (y k-t)
def q0 {N:ℕ}(z:Fin N->ℤ)(s:Fs (Fin N->ℤ)):Prop :=s.Nonempty/\(∀w∈s,∀k,w k=z k\/w k=z k+1)/\(∀b∈s,∀a∈s,b<=a\/a<=b)
lemma q1 (d:J)(m:ℕ)(hm:0 < m) :
  Int.ceil ((m:J)*d)=∑r:Fin m,Int.ceil (d-(r.val:J)/(m:J)):=by
 have c:(0:J) < (m:J):=(by positivity);set n:ℤ:=Int.ceil ((m:J)*d);have G:(n:J)-1 < (m:J)*d:=(by have:=Int.ceil_lt_add_one ((m:J)*d);linarith);have L:(m:J)*d<=(n:J):=Int.le_ceil _;set q:ℤ:=(n-1)/(m:ℤ);set j:ℤ:=(n-1) % (m:ℤ);have e:(0:ℤ) < (m:ℤ):=Int.natCast_pos.mpr hm;have k:0<=j:=Int.emod_nonneg (n-1) e.ne';have l:j < (m:ℤ):=Int.emod_lt_of_pos (n-1) e;have t:(m:ℤ)*q+j=n-1:=(by dsimp only[q,j];exact Int.mul_ediv_add_emod (n-1) (m:ℤ));have Q:(m:J)*(q:J)+(j:J)=(n:J)-1:=(by exact_mod_cast t)
 have i:∀r:Fin m,
   Int.ceil (d-(r.val:J)/(m:J))=if (r.val:ℤ)<=j then q+1 else q:=by
  intro r
  split_ifs with w
  . rw[ceil_eq_iff];have V:(r.val:J)<=(j:J):=(by exact_mod_cast w);have y:(0:J)<=(r.val:J):=(by positivity);have P:(j:J)+1<=(m:J):=(by exact_mod_cast (Int.add_one_le_iff.mpr l));constructor
    . push_cast;have s:(m:J)*(q:J) < (m:J)*d-(r.val:J):=(by linarith);have p:(m:J)*(q:J) < (m:J)*(d-(r.val:J)/(m:J)):=(by rw[mul_sub,mul_div_cancel₀ _ c.ne'];exact s);have W:=lt_of_mul_lt_mul_left p c.le;linarith
    . push_cast;have s:(m:J)*d-(r.val:J)<=(m:J)*((q:J)+1):=(by linarith);have p:(m:J)*(d-(r.val:J)/(m:J))<=(m:J)*((q:J)+1):=(by rw[mul_sub,mul_div_cancel₀ _ c.ne'];exact s);exact le_of_mul_le_mul_left p c
  . rw[ceil_eq_iff];push Not at w;have F:(j:J)+1<=(r.val:J):=(by exact_mod_cast (Int.add_one_le_iff.mpr w));have z:(r.val:J) < (m:J):=(by exact_mod_cast r.isLt);constructor
    . have v:(0:J)<=(j:J):=(by exact_mod_cast k);have s:(m:J)*((q:J)-1) < (m:J)*d-(r.val:J):=(by have U:(m:J)*((q:J)-1)=(m:J)*(q:J)-(m:J):=(by ring);linarith);have p:(m:J)*((q:J)-1) < (m:J)*(d-(r.val:J)/(m:J)):=(by rw[mul_sub (m:J) d,mul_div_cancel₀ _ c.ne'];exact s);exact lt_of_mul_lt_mul_left p c.le
    . have s:(m:J)*d-(r.val:J)<=(m:J)*(q:J):=(by linarith);have p:(m:J)*(d-(r.val:J)/(m:J))<=(m:J)*(q:J):=(by rw[mul_sub,mul_div_cancel₀ _ c.ne'];exact s);exact le_of_mul_le_mul_left p c
 simp_rw[i]
 have f:∑r:Fin m,(if (r.val:ℤ)<=j then q+1 else q) =
   (∑r:Fin m,q)+∑r∈univ.filter (fun r:Fin m=>(r.val:ℤ)<=j),(1:ℤ):=by
  rw[sum_ite,sAd];have u:∑r∈univ.filter (fun r:Fin m=>(r.val:ℤ)<=j),q +∑r∈univ.filter (fun r:Fin m=>¬ (r.val:ℤ)<=j),q=∑r:Fin m,q :=sum_filter_add_sum_filter_not _ _ _;linarith
 rw[f,sCo,cUn,ccf,nsmul_eq_mul,sCo,nsmul_eq_mul,mO]
 have o:((univ.filter (fun r:Fin m=>(r.val:ℤ)<=j)).card:ℤ)=j+1:=by
  have T:(univ.filter (fun r:Fin m=>(r.val:ℤ)<=j)).card=j.toNat+1:=by
   have g:j.toNat < m:=(by omega)
   have R:univ.filter (fun r:Fin m=>(r.val:ℤ)<=j) =
     (frg (j.toNat+1)).attach.image (fun x=>⟨x.1,by have:=mRg.mp x.2;omega⟩):=by
    ext r;simp only[mfl,mu,true_and,mim,mem_attach,mRg,Subtype.exists];constructor
    . intro w;exact⟨r.val,by omega,Fin.ext rfl⟩
    . rintro⟨a,ha,rfl⟩;change (a:ℤ)<=j;omega
   rw[R,Finset.card_image_of_injective _ (fun a b h=>se (ca Fin.val h)),card_attach,card_range]
  omega
 rw[o];linarith
lemma q2 {N:ℕ}{z:Fin N->ℤ}{s:Fs (Fin N->ℤ)}(hs:q0 z s){w:(Fin N->ℤ)->J}(d:∀v∈s,0 < w v)(c:∑v∈s,w v=1){v:Fin N->ℤ}(R:v∈s){t:J}(W:0 < t)(V:t < 1)(U:∑u∈s.filter (fun u=>v < u),w u<=t)(T:t < (∑u∈s.filter (fun u=>v < u),w u)+w v) :
  p9 (∑u∈s,w u•(fun k=>(u k:J))) t=v:=by
 funext k;set p:J:=(∑u∈s,w u•(fun k=>(u k:J))) k;have b:p=∑u∈s,w u*(u k:J):=(by simp[p,Finset.sum_apply,smul_eq_mul])
 have F:(z k:J)<=p:=by
  rw[b]
  calc (z k:J)=∑u∈s,w u*(z k:J):=by rw[<-sum_mul,c,oM]
    _<=∑u∈s,w u*(u k:J):=sLs fun u hu=>by
        apply mll _ (d u hu).le;rcases hs.2.1 u hu k with h | h <;> simp[h]
 have y:p<=(z k:J)+1:=by
  rw[b]
  calc ∑u∈s,w u*(u k:J)
      ≤∑u∈s,w u*((z k:J)+1):=sLs fun u hu=>by
        apply mll _ (d u hu).le;rcases hs.2.1 u hu k with h | h <;> simp[h]
    _=(z k:J)+1:=by rw[<-sum_mul,c,oM]
 change Int.ceil (p-t)=v k;rw[ceil_eq_iff];rcases hs.2.1 v R k with g | g
 ·
  rw[g]
  have G:p<=(z k:J)+∑u∈s.filter (fun u=>v < u),w u:=by
   rw[b,<-sum_filter_add_sum_filter_not s (fun u=>v < u)];have Y:∑u∈s.filter (fun u=>v < u),w u*(u k:J) ≤ ∑u∈s.filter (fun u=>v < u),w u*((z k:J)+1) :=sLs fun u hu=>mll (by rcases hs.2.1 u (mfl.mp hu).1 k with h | h <;> simp[h]) (d u (mfl.mp hu).1).le
   have X:∑u∈s.filter (fun u=>¬ v < u),w u*(u k:J) =
     ∑u∈s.filter (fun u=>¬ v < u),w u*(z k:J):=by
    apply fsc0;intro u hu;rcases mfl.mp hu with ⟨e,j⟩
    have i:u<=v:=by
     rcases hs.2.2 u e v R with h | h
     . exact h
     . by_cases x:v=u
       . exact x ▸ le_rfl
       . exact (j (lt_of_le_of_ne h x)).elim
    have n:u k=z k:=(by have o:u k<=z k:=g ▸ i k;rcases hs.2.1 u e k with h | h <;> omega);rw[n]
   have a:∑u∈s.filter (fun u=>v < u),w u +
     ∑u∈s.filter (fun u=>¬ v < u),w u=1:=by
    rw[sum_filter_add_sum_filter_not];exact c
   have o:∑u∈s.filter (fun u=>v < u),w u*((z k:J)+1) =(∑u∈s.filter (fun u=>v < u),w u)*((z k:J)+1):=(sum_mul _ _ _).symm;have Q:∑u∈s.filter (fun u=>¬ v < u),w u*(z k:J) =(∑u∈s.filter (fun u=>¬ v < u),w u)*(z k:J):=(sum_mul _ _ _).symm
   have r:(∑u∈s.filter (fun u=>v < u),w u)*((z k:J)+1) +(∑u∈s.filter (fun u=>¬ v < u),w u)*(z k:J) =
     (z k:J)+∑u∈s.filter (fun u=>v < u),w u:=by
    linear_combination (z k:J)*a
   linarith
  exact⟨by linarith,by linarith⟩
 ·
  rw[g]
  have L:(z k:J)+(∑u∈s.filter (fun u=>v < u),w u)+w v<=p:=by
   rw[b,<-sum_filter_add_sum_filter_not s (fun u=>v<=u)]
   have Y:∑u∈s.filter (fun u=>v<=u),w u*(u k:J) =
     ∑u∈s.filter (fun u=>v<=u),w u*((z k:J)+1):=by
    apply fsc0;intro u hu;rcases mfl.mp hu with ⟨e,i⟩;have n:u k=z k+1:=(by have o:z k+1<=u k:=g ▸ i k;rcases hs.2.1 u e k with h | h <;> omega);rw[n];push_cast;rfl
   have X:∑u∈s.filter (fun u=>¬ v<=u),w u*(z k:J) ≤ ∑u∈s.filter (fun u=>¬ v<=u),w u*(u k:J) :=sLs fun u hu=>mll (by rcases hs.2.1 u (mfl.mp hu).1 k with h | h <;> simp[h]) (d u (mfl.mp hu).1).le
   have l:s.filter (fun u=>v<=u)=insert v (s.filter (fun u=>v < u)):=by
    ext u;simp only[mfl,mIs];constructor
    . rintro⟨hu,i⟩
      by_cases h:u=v;· left;exact h
      . right;exact⟨hu,lt_of_le_of_ne i (Ne.symm h)⟩
    . rintro (rfl | ⟨hu,P⟩)
      . exact⟨R,le_rfl⟩
      . exact⟨hu,P.le⟩
   have f:v∉s.filter (fun u=>v < u):=(by simp)
   have q:∑u∈s.filter (fun u=>v<=u),w u =
     w v+∑u∈s.filter (fun u=>v < u),w u:=by
    rw[l,sum_insert f]
   have a:∑u∈s.filter (fun u=>v<=u),w u +
     ∑u∈s.filter (fun u=>¬ v<=u),w u=1:=by
    rw[sum_filter_add_sum_filter_not];exact c
   have o:∑u∈s.filter (fun u=>v<=u),w u*((z k:J)+1) =(∑u∈s.filter (fun u=>v<=u),w u)*((z k:J)+1):=(sum_mul _ _ _).symm;have Q:∑u∈s.filter (fun u=>¬ v<=u),w u*(z k:J) =(∑u∈s.filter (fun u=>¬ v<=u),w u)*(z k:J):=(sum_mul _ _ _).symm
   have r:(∑u∈s.filter (fun u=>v<=u),w u)*((z k:J)+1) +(∑u∈s.filter (fun u=>¬ v<=u),w u)*(z k:J) =
     (z k:J)+∑u∈s.filter (fun u=>v<=u),w u:=by
    linear_combination (z k:J)*a
   linarith
  push_cast;exact⟨by linarith,by linarith⟩
lemma q3 {N:ℕ}{z:Fin N->ℤ}{s:Fs (Fin N->ℤ)}(hs:q0 z s){w:(Fin N->ℤ)->J}(P:∀v∈s,0 < w v)(L:∑v∈s,w v=1){t:J}(h2:0 < t)(h4:t < 1) :
  ∃v∈s,p9 (∑u∈s,w u•(fun k=>(u k:J))) t=v:=by
 let a:(Fin N->ℤ)->J:=fun v=>∑u∈s.filter (fun u=>v < u),w u
 have U:∃e∈s,∀u∈s,u<=e:=by
  obtain⟨e,n,h0⟩:=exists_max_image s (fun u=>∑k,u k) hs.1;refine⟨e,n,fun u hu=>?_⟩;rcases hs.2.2 u hu e n with h | h
  . exact h
  . have c0:=h0 u hu
    have g:∀k,e k=u k:=by
     by_contra hne;push Not at hne
     obtain⟨f,G⟩:=hne;have o:e f < u f:=lt_of_le_of_ne (h f) G;have f2:∑k,e k < ∑k,u k :=sum_lt_sum (fun k _=>h k) ⟨f,mu f,o⟩;omega
    exact (funext g) ▸ le_rfl
 obtain⟨e,n,F⟩:=U;have W:a e=0:=(by apply sum_eq_zero;intro u hu;rcases mfl.mp hu with ⟨d,o⟩;exact absurd (F u d) (not_le_of_gt o));let Z:=s.filter (fun v=>a v<=t);have X:Z.Nonempty:=⟨e,mfl.mpr ⟨n,W ▸ h2.le⟩⟩;obtain⟨c,y,x⟩:=exists_max_image Z a X;rcases mfl.mp y with ⟨b,R⟩;refine⟨c,b,q2 hs P L b h2 h4 R ?_⟩;let Y:=s.filter (fun u=>u < c)
 by_cases f0:Y.Nonempty
 ·
  obtain⟨i,r,q⟩:=exists_max_image Y (fun u=>∑k,u k) f0;rcases mfl.mp r with ⟨j,l⟩
  have p:∀u∈Y,u<=i:=by
   intro u hu;rcases hs.2.2 u (mfl.mp hu).1 i j with h | h
   . exact h
   . have c0:=q u hu
     have g:∀k,i k=u k:=by
      by_contra hne;push Not at hne
      obtain⟨f,G⟩:=hne;have o:=lt_of_le_of_ne (h f) G;have:=sum_lt_sum (fun k _=>h k) ⟨f,mu f,o⟩;omega
     exact (funext g) ▸ le_rfl
  have V:s.filter (fun u=>i < u)=insert c (s.filter (fun u=>c < u)):=by
   ext u;simp only[mfl,mIs];constructor
   . rintro⟨d,o⟩;rcases hs.2.2 u d c b with c0 | T
     . by_cases g:u=c
       . left;exact g
       . have:u<=i:=p u (mfl.mpr ⟨d,lt_of_le_of_ne c0 g⟩);exact absurd this (not_le_of_gt o)
     . by_cases g:u=c
       . left;exact g
       . right;exact⟨d,lt_of_le_of_ne T (Ne.symm g)⟩
   . rintro (rfl | ⟨d,o⟩)
     . exact⟨b,l⟩
     . exact⟨d,lt_trans l o⟩
  have f1:a i=a c+w c:=(by dsimp only[a];rw[V,sum_insert (by simp)];ring)
  by_contra T
  push Not at T;have Q:i∈Z:=mfl.mpr ⟨j,f1 ▸ T⟩;have:=x i Q;linarith [P c b]
 ·
  have h1:s=insert c (s.filter (fun u=>c < u)):=by
   ext u;simp only[mIs,mfl];constructor
   . intro hu
     by_cases g:u=c
     . left;exact g
     . right;refine⟨hu,?_⟩
       rcases hs.2.2 u hu c b with c0 | T
       . exfalso;exact f0 ⟨u,mfl.mpr ⟨hu,lt_of_le_of_ne c0 g⟩⟩
       . exact lt_of_le_of_ne T (Ne.symm g)
   . rintro (rfl | ⟨hu,_⟩);exact b;exact hu
  have h3:a c+w c=1:=(by rw[<-L,h1,sum_insert (by simp)];dsimp only[a];ring);linarith
lemma q4 {N:ℕ}{z:Fin N->ℤ}{s:Fs (Fin N->ℤ)}(hs:q0 z s){w:(Fin N->ℤ)->J}(c:∀v∈s,0 < w v)(d:∑v∈s,w v=1)(v:Fin N->ℤ) : v∈s<->∃a b:J,0<=a/\a < b/\b<=1/\
   ∀t∈Ioo a b,p9 (∑u∈s,w u•(fun k=>(u k:J))) t=v:=by
 constructor
 . intro q;let a:=∑u∈s.filter (fun u=>v < u),w u;let b:=a+w v;have g:0<=a:=sum_nonneg fun u hu=>(c u (mfl.mp hu).1).le;have o:a < b:=lt_add_of_pos_right a (c v q)
   have f:b<=1:=by
    have i:insert v (s.filter (fun u=>v < u))⊆s:=by
     intro u hu;rcases mIs.mp hu with rfl | p
     . exact q
     . exact (mfl.mp p).1
    calc b=∑u∈insert v (s.filter (fun u=>v < u)),w u:=by
          rw[sum_insert (by simp)];ring
      _<=∑u∈s,w u:=Finset.sum_le_sum_of_subset_of_nonneg i (fun u hu _=>(c u hu).le)
      _=1:=d
   refine⟨a,b,g,o,f,fun t ⟨l,j⟩ =>q2 hs c d q (lt_of_le_of_lt g l) (lt_of_lt_of_le j f) l.le j⟩
 . rintro⟨a,b,g,o,f,ht⟩;let h:=(a+b)/2;have e:h∈Ioo a b:=⟨by dsimp only[h];linarith,by dsimp only[h];linarith⟩;obtain⟨u,hu,n⟩:=q3 hs c d (t:=h) (by dsimp only[h];linarith) (by dsimp only[h];linarith);rw[ht h e] at n;exact n ▸ hu
lemma q5 {N:ℕ}{z:Fin N->ℤ}{s:Fs (Fin N->ℤ)}(hs:q0 z s){h:J}(hh:0 < h) :
  AffineIndependent J (fun v:s=>fun k:Fin N=>h*(v.1 k:J)):=by
 rw[affineIndependent_iff];intro t c l V
 by_contra hne
 push Not at hne;let nz:=t.filter (fun v=>c v≠0);have T:nz.Nonempty:=(by rcases hne with ⟨v,Z,F⟩;exact⟨v,mfl.mpr ⟨Z,F⟩⟩);obtain⟨d,x,w⟩:=exists_max_image nz (fun v=>∑k,v.1 k) T;rcases mfl.mp x with ⟨o,p⟩
 have R:∃v'∈nz,v'≠d:=by
  by_contra hall
  push Not at hall
  have i:∑v∈t,c v=c d:=by
   rw[sum_eq_single d]
   . intro v Z r;by_contra F;exact r (hall v (mfl.mpr ⟨Z,F⟩))
   . intro h';exact absurd o h'
  rw[i] at l;exact p l
 obtain⟨v',P,Q⟩:=R;obtain⟨b,g,n⟩:=exists_max_image (nz.erase d) (fun v=>∑k,v.1 k) ⟨v',mer.mpr ⟨Q,P⟩⟩;have u:b∈nz:=mem_of_mem_erase g;have e:b≠d:=(mer.mp g).1
 have f:b.1 < d.1:=by
  rcases hs.2.2 b.1 b.2 d.1 d.2 with W | f0
  . exact lt_of_le_of_ne W (fun h=>e (se h))
  . have W:=w b u
    have Y:∀k,d.1 k=b.1 k:=by
     by_contra h;push Not at h;obtain⟨k,hk⟩:=h
     have:=sum_lt_sum (fun j _=>f0 j) ⟨k,mu k,lt_of_le_of_ne (f0 k) hk⟩;omega
    exact absurd (se (funext Y).symm) e
 have y:∃a:Fin N,b.1 a=z a/\d.1 a=z a+1:=by
  have:∃a,b.1 a < d.1 a:=by
   by_contra hall;push Not at hall
   exact f.ne (funext fun k=>lA (f.le k) (hall k))
  rcases this with ⟨a,f1⟩
  rcases hs.2.1 b.1 b.2 a with h1 | h1 <;>
   rcases hs.2.1 d.1 d.2 a with h2 | h2 <;> try omega
  exact⟨a,h1,h2⟩
 rcases y with ⟨a,U,X⟩
 have L:∀v∈nz,v≠d->v.1 a=z a:=by
  intro v Z r
  have W:v.1<=b.1:=by
   rcases hs.2.2 v.1 v.2 b.1 b.2 with h | h
   . exact h
   . have c0:=n v (mer.mpr ⟨r,Z⟩)
     have Y:∀k,b.1 k=v.1 k:=by
      by_contra h1;push Not at h1;obtain⟨k,hk⟩:=h1
      have:=sum_lt_sum (fun j _=>h j) ⟨k,mu k,lt_of_le_of_ne (h k) hk⟩;omega
     exact (funext Y) ▸ le_rfl
  have h1:v.1 a<=z a:=U ▸ W a;rcases hs.2.1 v.1 v.2 a with h | h <;> omega
 have q:∑v∈t,c v*(h*(v.1 a:J))=0:=(by have:=congr_fun V a;simpa[Finset.sum_apply,smul_eq_mul] using this)
 have G:∑v∈t,c v*(h*(v.1 a:J)) =
   h*((z a:J)*(∑v∈t,c v)+c d):=by
  have h1:∑v∈t,c v*(h*(v.1 a:J))-∑v∈t,h*(z a:J)*c v =
    ∑v∈t,c v*(h*((v.1 a:J)-(z a:J))):=by
   rw[<-sSd];apply fsc0;intro v _;ring
  have h2:∑v∈t,c v*(h*((v.1 a:J)-(z a:J)))=h*c d:=by
   rw[sum_eq_single d]
   . rw[X];push_cast;ring
   . intro v Z r
     by_cases F:c v=0
     . rw[F,zM]
     . rw[L v (mfl.mpr ⟨Z,F⟩) r];ring
   . intro h';exact absurd o h'
  have h3:∑v∈t,h*(z a:J)*c v=h*(z a:J)*∑v∈t,c v :=(mul_sum t c (h*(z a:J))).symm;linarith
 rw[G,l,mZ,zA] at q;exact p ((mul_eq_zero.mp q).resolve_left hh.ne')
def q6 {N:ℕ}(Q:Fs (Fin N->ℤ)):Fs (Fin N->ℤ) :=Q.biUnion fun z=>univ.image fun b:Fin N->Bool=>fun k=>z k+if b k then 1 else 0
lemma q7 {v E:Type*}[ACG E][Module J E](f:v->E)(o:Fs v){x:E}(y:x∈convexHull J (f '' (o:Set v))) : ∃ (b:Fs v) (w:v->J),b⊆o/\(∀i∈b,0 < w i)/\(∑i∈b,w i=1)/\
   (∑i∈b,w i•f i=x):=by
 rw[convexHull_eq] at y;rcases y with ⟨ι,t,c,p,L,e,s,F⟩;have G:t.Nonempty:=(by by_contra W;rw[not_nonempty_iff_eq_empty] at W;rw[W,sum_empty] at e;norm_num at e);have d:∀a∈t,∃i∈o,f i=p a:=(by intro a h;rcases s a h with ⟨i,hi,X⟩;exact⟨i,hi,X⟩);obtain⟨U,P⟩:=G;let R:v:=cc (d U P);let g:ι->v:=fun a=>if h:a∈t then cc (d a h) else R;let w:v->J:=fun i=>∑a∈t.filter (fun a=>g a=i),c a;have k:∀i∈o,0<=w i:=fun i _=>sum_nonneg fun a h=>L a (mfl.mp h).1;have l:Set.PairwiseDisjoint (o:Set v) (fun i=>t.filter (fun a=>g a=i)):=(by intro i _ j _ Y;show Disjoint _ _;rw[Finset.disjoint_left];intro a c0 Z;exact Y ((mfl.mp c0).2.symm.trans (mfl.mp Z).2))
 have z:o.biUnion (fun i=>t.filter (fun a=>g a=i))=t:=by
  ext a;simp only[mbu,mfl];constructor
  . rintro⟨_,_,h,_⟩;exact h
  . intro h;refine⟨g a,?_,h,rfl⟩;simp only[g,dif_pos h];exact (ccs (d a h)).1
 have r:∑i∈o,w i=1:=(by rw[<-e];dsimp only[w];rw[<-Finset.sum_biUnion l,z])
 have q:∑i∈o,w i•f i=x:=by
  rw[<-F,Finset.centerMass_eq_of_sum_1 t p e];dsimp only[w];simp_rw[sum_smul]
  have u:∑i∈o,∑a∈t.filter (fun a=>g a=i),c a•f i =
    ∑i∈o,∑a∈t.filter (fun a=>g a=i),c a•p a:=by
   apply fsc0;intro i _;apply fsc0;intro a h;rcases mfl.mp h with ⟨V,T⟩;rw[<-T];dsimp only[g];rw[dif_pos V,(ccs (d a V)).2]
  rw[u,<-Finset.sum_biUnion l,z]
 let b:=o.filter (fun i=>0 < w i);refine⟨b,w,filter_subset _ _,fun i hi=>(mfl.mp hi).2,?_,?_⟩
 . rw[<-r];exact sum_subset (filter_subset _ _) fun i hi Q =>lA (le_of_not_gt fun n=>Q (mfl.mpr ⟨hi,n⟩)) (k i hi)
 . rw[<-q];exact sum_subset (filter_subset _ _) fun i hi Q=>by
    have W:w i=0:=lA (le_of_not_gt fun n=>Q (mfl.mpr ⟨hi,n⟩)) (k i hi);rw[W,zs]
def fC {N:ℕ}(Q:Fs (Fin N->ℤ))(h:J)(hh:0 < h):GS N :=
 let V:=q6 Q;let eV:Fin V.card≃V:=V.equivFin.symm;let c:Fin V.card->(Fin N->ℤ):=fun i=>(eV i).1;have d:Function.Injective c:=fun i j p0=>eV.injective (se p0)
 { nV:=V.card
   pos:=fun i k=>h*(c i k:J)
   sx:=univ.filter fun σ=>∃z∈Q,q0 z (σ.image c)
   nM:=fun σ Y=>by
    rcases (mfl.mp Y).2 with ⟨z,_,hs⟩;exact Finset.image_nonempty.mp hs.1
   dC:=fun σ Y τ h5 h6=>by
    rcases (mfl.mp Y).2 with ⟨z,r2,hs⟩;refine mfl.mpr ⟨mu _,z,r2,h6.image c,?_,?_⟩
    . intro w hw;exact hs.2.1 w (fisi h5 hw)
    . intro c0 i0 Z h7;exact hs.2.2 c0 (fisi h5 i0) Z (fisi h5 h7)
   aI:=fun σ Y=>by
    rcases (mfl.mp Y).2 with ⟨z,_,hs⟩
    let u1:σ≃σ.image c :=
     Equiv.ofBijective (fun i=>⟨c i.1,miom c i.2⟩) ⟨fun a b v=>se (d (ca (fun x:↑(σ.image c)=>x.1) v)),
       fun⟨w,hw⟩=>by rcases mim.mp hw with ⟨i,hi,rfl⟩;exact⟨⟨i,hi⟩,rfl⟩⟩
    exact (q5 hs hh).comp_embedding u1.toEmbedding
   iF:=fun σ Y τ h5=>by
    apply Set.Subset.antisymm
    . rintro x ⟨r1,r0⟩;rcases (mfl.mp Y).2 with ⟨p2,_,f1⟩;rcases (mfl.mp h5).2 with ⟨p1,_,f0⟩;obtain⟨e,c0,n,t,o,s⟩ :=q7 (fun (i:Fin V.card) k=>h*(c i k:J)) σ r1;obtain⟨f,Z,g,R,r,P⟩ :=q7 (fun (i:Fin V.card) k=>h*(c i k:J)) τ r0;let y:Fin N->J:=fun k=>x k/h
      have u0:∑u∈e.image c,(fun u=>if hu:∃i∈e,c i=u then c0 (cc hu) else 0) u •
        (fun k=>(u k:J))=y:=by
       rw[sum_image (fun a _ b _ v=>d v)];funext k;have h1:=congr_fun s k;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,y] at h1 ⊢;rw[<-h1,sum_div];apply fsc0;intro i hi;have p:∃j∈e,c j=c i:=⟨i,hi,rfl⟩;rw[dif_pos p,d (ccs p).2];field_simp[hh.ne']
      have t0:∑u∈f.image c,(fun u=>if hu:∃i∈f,c i=u then Z (cc hu) else 0) u •
        (fun k=>(u k:J))=y:=by
       rw[sum_image (fun a _ b _ v=>d v)];funext k;have h2:=congr_fun P k;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,y] at h2 ⊢;rw[<-h2,sum_div];apply fsc0;intro i hi;have p:∃j∈f,c j=c i:=⟨i,hi,rfl⟩;rw[dif_pos p,d (ccs p).2];field_simp[hh.ne']
      have G:e.Nonempty:=(by by_contra h;rw[not_nonempty_iff_eq_empty] at h;rw[h,sum_empty] at o;norm_num at o);have F:f.Nonempty:=(by by_contra h;rw[not_nonempty_iff_eq_empty] at h;rw[h,sum_empty] at r;norm_num at r);have U:q0 p2 (e.image c) :=⟨G.image _,fun u hu=>f1.2.1 u (fisi n hu),fun h4 X h3 W=>f1.2.2 h4 (fisi n X) h3 (fisi n W)⟩;have T:q0 p1 (f.image c) :=⟨F.image _,fun u hu=>f0.2.1 u (fisi g hu),fun h4 X h3 W=>f0.2.2 h4 (fisi g X) h3 (fisi g W)⟩
      have q:e⊆f:=by
       intro i hi;have i2:c i∈e.image c:=miom c hi
       have h0:=q4 U (w:=fun u=>if hu:∃j∈e,c j=u then c0 (cc hu) else 0) (fun u hu=>by
         rcases mim.mp hu with ⟨j,hj,rfl⟩;have p:∃l∈e,c l=c j:=⟨j,hj,rfl⟩;rw[dif_pos p];exact t _ (ccs p).1)
        (by rw[sum_image (fun a _ b _ v=>d v),<-o];apply fsc0;intro j hj;have p:∃l∈e,c l=c j:=⟨j,hj,rfl⟩;rw[dif_pos p,d (ccs p).2]) (c i)
       have f2:=q4 T (w:=fun u=>if hu:∃j∈f,c j=u then Z (cc hu) else 0) (fun u hu=>by
         rcases mim.mp hu with ⟨j,hj,rfl⟩;have p:∃l∈f,c l=c j:=⟨j,hj,rfl⟩;rw[dif_pos p];exact R _ (ccs p).1)
        (by rw[sum_image (fun a _ b _ v=>d v),<-r];apply fsc0;intro j hj;have p:∃l∈f,c l=c j:=⟨j,hj,rfl⟩;rw[dif_pos p,d (ccs p).2]) (c i)
       rw[u0] at h0;rw[t0] at f2;have i1:c i∈f.image c:=f2.mpr (h0.mp i2);rcases mim.mp i1 with ⟨j,hj,p0⟩;exact d p0 ▸ hj
      have L:e⊆σ∩τ:=Finset.subset_inter n (q.trans g);rw[<-s];exact (convex_convexHull J _).sum_mem (fun i hi=>(t i hi).le) o (fun i hi=>sch J _ ⟨i,L hi,rfl⟩)
    . exact Set.subset_inter (convexHull_mono (image_mono (coe_subset.mpr Finset.inter_subset_left))) (convexHull_mono (image_mono (coe_subset.mpr Finset.inter_subset_right))) }
lemma q8 {N:ℕ}{h:J}(hh:0 < h){z:Fin N->ℤ}{x:Fin N->J}(hx:x∈gC h z) : ∃ (s:Fs (Fin N->ℤ)),q0 z s/\(∀w∈s,∃t∈Ioo (0:J) 1,w=p9 (fun k=>x k/h) t)/\
   x∈convexHull J ((fun (w:Fin N->ℤ) k=>h*(w k:J)) '' (s:Set (Fin N->ℤ))):=by
 let f:Fin N->J:=fun k=>x k/h-(z k:J)
 have u:∀k,0<=f k/\f k<=1:=fun k=>by
  have ⟨hlo,hhi⟩:=hx k;constructor
  . dsimp only[f];rw[sub_nonneg,le_div_iff₀ hh];linarith
  . dsimp only[f];rw[sub_le_iff_le_add,div_le_iff₀ hh];linarith
 let T:Fs J:=(univ.image f)∪{0,1};have r1:(0:J)∈T:=(by simp[T]);have r0:(1:J)∈T:=(by simp[T]);have p0:2<=T.card:=(by have i0:({0,1}:Fs J)⊆T:=fun a ha=>Finset.mem_union_right _ ha;have f1:({0,1}:Fs J).card=2:=(by simp);exact f1 ▸ card_le_card i0);obtain⟨m,hm⟩:∃m,T.card=m+2:=⟨T.card-2,by omega⟩;let c:Fin (m+2) ↪o J:=T.orderEmbOfFin hm
 have h7:c 0=0:=by
  apply lA
  . have h3:∃j,c j=0:=(by have p:(0:J)∈(T:Set J):=r1;rw[<-Finset.range_orderEmbOfFin T hm] at p;exact p);rcases h3 with ⟨j,hj⟩;exact hj ▸ c.monotone (Fin.zero_le j)
  . have v:c 0∈T:=Finset.orderEmbOfFin_mem T hm 0;simp only[T,Finset.mem_union,mim,mu,true_and,mIs,mSg] at v;rcases v with ⟨k,hk⟩ | h0 | p
    . exact hk ▸ (u k).1
    . linarith
    . linarith
 have L:c (Fin.last (m+1))=1:=by
  apply lA
  . have W:c (Fin.last (m+1))∈T:=Finset.orderEmbOfFin_mem T hm _;simp only[T,Finset.mem_union,mim,mu,true_and,mIs,mSg] at W;rcases W with ⟨k,hk⟩ | h0 | p
    . exact hk ▸ (u k).2
    . linarith
    . linarith
  . have f2:∃j,c j=1:=(by have p:(1:J)∈(T:Set J):=r0;rw[<-Finset.range_orderEmbOfFin T hm] at p;exact p);rcases f2 with ⟨j,hj⟩;exact hj ▸ c.monotone (Fin.le_last j)
 let b:Fin (m+1)->J:=fun i=>(c i.castSucc+c i.succ)/2;have g:∀i:Fin (m+1),b i∈Ioo (0:J) 1:=fun i=>(by have i2:c i.castSucc < c i.succ:=c.strictMono (Fin.castSucc_lt_succ (i:=i));have u1:0<=c i.castSucc:=h7 ▸ c.monotone (Fin.zero_le _);have u0:c i.succ<=1:=L ▸ c.monotone (Fin.le_last _);exact⟨by dsimp only[b];linarith,by dsimp only[b];linarith⟩);let R:Fin (m+1)->(Fin N->ℤ):=fun i=>p9 (fun k=>x k/h) (b i)
 have d:∀i k,R i k=if b i < f k then z k+1 else z k:=by
  intro i k;change Int.ceil (x k/h-b i)=_;have p2:x k/h-b i=(z k:J)+(f k-b i):=(by dsimp only[f];ring);rw[p2];have ⟨ht0,ht1⟩:=g i;have ⟨hf0,hf1⟩:=u k
  split_ifs with i2
  . rw[ceil_eq_iff];push_cast;constructor <;> linarith
  . rw[ceil_eq_iff];constructor <;> linarith
 let s:Fs (Fin N->ℤ):=univ.image R
 have hs:q0 z s:=by
  refine⟨Finset.univ_nonempty.image R,?_,?_⟩
  . intro w hw k;rcases mim.mp hw with ⟨i,_,rfl⟩;rw[d i k];split_ifs;right;rfl;left;rfl
  . intro t0 c0 r2 Z;rcases mim.mp c0 with ⟨n,_,rfl⟩;rcases mim.mp Z with ⟨l,_,rfl⟩;rcases le_total n l with F | F
    . right;intro k;rw[d n k,d l k]
      have p1:b n<=b l:=(by dsimp only[b];have p:=c.monotone (Fin.castSucc_le_castSucc_iff.mpr F);have h2:=c.monotone (Fin.succ_le_succ_iff.mpr F);linarith)
      by_cases p:b n < f k <;> by_cases h2:b l < f k <;> simp[p,h2]
      linarith
    . left;intro k;rw[d n k,d l k]
      have p1:b l<=b n:=(by dsimp only[b];have p:=c.monotone (Fin.castSucc_le_castSucc_iff.mpr F);have h2:=c.monotone (Fin.succ_le_succ_iff.mpr F);linarith)
      by_cases p:b n < f k <;> by_cases h2:b l < f k <;> simp[p,h2]
      linarith
 refine⟨s,hs,fun w hw=>by
  rcases mim.mp hw with ⟨i,_,rfl⟩;exact⟨b i,g i,rfl⟩,?_⟩
 let e:Fin (m+1)->J:=fun i=>c i.succ-c i.castSucc;have P:∀i,0<=e i:=fun i=>sub_nonneg.mpr (c.monotone (Fin.castSucc_lt_succ (i:=i)).le)
 have q:∑i:Fin (m+1),e i=1:=by
  have y:∀ (r:ℕ) (hr:r<=m+1),∑i∈univ.filter (fun i:Fin (m+1)=>i.val < r),e i =
     c ⟨r,by omega⟩-c 0:=by
   intro r
   induction r with
   | zero=>intro _;simp
   | succ G h4 =>
    intro hr
    have Q:univ.filter (fun i:Fin (m+1)=>i.val < G+1) =
      insert ⟨G,by omega⟩ (univ.filter (fun i:Fin (m+1)=>i.val < G)):=by
     ext i;simp only[mfl,mu,true_and,mIs,Fin.ext_iff];omega
    rw[Q,sum_insert (by simp),h4 (by omega)];have h6:(⟨G,by omega⟩:Fin (m+1)).succ=⟨G+1,by omega⟩:=Fin.ext rfl;have h5:(⟨G,by omega⟩:Fin (m+1)).castSucc=⟨G,by omega⟩:=Fin.ext rfl;dsimp only[e];rw[h6,h5];ring
  have i1:univ.filter (fun i:Fin (m+1)=>i.val < m+1)=univ:=(by ext i;simp only[mfl,mu,true_and,iff_true];exact i.isLt);rw[<-i1,y (m+1) le_rfl,h7,sZ];exact L
 have Y:∑i:Fin (m+1),e i•(fun k=>h*(R i k:J))=x:=by
  funext k;simp only[Finset.sum_apply];have V:∃j,c j=f k:=(by have p:f k∈(T:Set J):=Finset.mem_union_left _ (miom f (mu k));rw[<-Finset.range_orderEmbOfFin T hm] at p;exact p);rcases V with ⟨j,hj⟩
  have U:∑i:Fin (m+1),e i*(R i k:J)=(z k:J)+f k:=by
   have X:∀i:Fin (m+1),b i < f k<->i.val < j.val:=by
    intro i;rw[<-hj];have i2:c i.castSucc < c i.succ:=c.strictMono (Fin.castSucc_lt_succ (i:=i));constructor
    . intro h
      by_contra hge;push Not at hge
      have F:c j<=c i.castSucc:=c.monotone (by rw[le_iff_val_le_val];simpa using hge);dsimp only[b] at h;linarith
    . intro h;have F:c i.succ<=c j:=c.monotone (by rw[le_iff_val_le_val,val_succ];omega);dsimp only[b];linarith
   have f0:∀i:Fin (m+1),
     e i*(R i k:J)=e i*(z k:J)+if i.val < j.val then e i else 0:=by
    intro i;rw[d i k]
    by_cases p:b i < f k
    . simp only[p,ite_true,(X i).mp p];push_cast;ring
    . simp only[p,ite_false,mt (X i).mpr p];ring
   simp_rw[f0];rw[sAd,<-sum_mul,q,oM,sum_ite,sum_const_zero,az]
   have y:∀ (r:ℕ) (hr:r<=m+1),∑i∈univ.filter (fun i:Fin (m+1)=>i.val < r),e i =
      c ⟨r,by omega⟩-c 0:=by
    intro r
    induction r with
    | zero=>intro _;simp
    | succ G h4 =>
     intro hr
     have Q:univ.filter (fun i:Fin (m+1)=>i.val < G+1) =
       insert ⟨G,by omega⟩ (univ.filter (fun i:Fin (m+1)=>i.val < G)):=by
      ext i;simp only[mfl,mu,true_and,mIs,Fin.ext_iff];omega
     rw[Q,sum_insert (by simp),h4 (by omega)];have h6:(⟨G,by omega⟩:Fin (m+1)).succ=⟨G+1,by omega⟩:=Fin.ext rfl;have h5:(⟨G,by omega⟩:Fin (m+1)).castSucc=⟨G,by omega⟩:=Fin.ext rfl;dsimp only[e];rw[h6,h5];ring
   rw[y j.val (by omega),h7,sZ,show (⟨j.val,by omega⟩:Fin (m+2))=j from Fin.ext rfl,hj]
  calc ∑i:Fin (m+1),e i*(h*(R i k:J))
      = h*∑i:Fin (m+1),e i*(R i k:J):=by rw[mul_sum];apply fsc0;intro i _;ring
    _=h*((z k:J)+f k):=by rw[U]
    _=x k:=by dsimp only[f];field_simp[hh.ne'];ring
 rw[<-Y];exact (convex_convexHull J _).sum_mem (fun i _=>P i) q (fun i _=>sch J _ ⟨R i,miom R (mu i),rfl⟩)
lemma q9 {N:ℕ}(h:J)(z:Fin N->ℤ) :
  Convex J (gC h z):=by
 intro g d f c a b j i e k;have ⟨l₁,u₁⟩:=d k;have ⟨l₂,u₂⟩:=c k;have n:a*(h*(z k:J))+b*(h*(z k:J))=h*(z k:J):=(by linear_combination (h*(z k:J))*e);have l:a*(h*((z k:J)+1))+b*(h*((z k:J)+1))=h*((z k:J)+1):=(by linear_combination (h*((z k:J)+1))*e);constructor <;> simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> nlinarith
lemma r3 {N:ℕ}{Q:Fs (Fin N->ℤ)}{h:J}(c:0 < h){z:Fin N->ℤ}{b:Fs (Fin (fC Q h c).nV)}(hs:q0 z (b.image (fun i=>((q6 Q).equivFin.symm i).1))) :
  (fC Q h c).gm b⊆gC h z:=by
 refine convexHull_min ?_ (q9 h z);rintro _ ⟨i,hi,rfl⟩ k;change h*(z k:J)<=h*((((q6 Q).equivFin.symm i).1 k:ℤ):J)/\h*((((q6 Q).equivFin.symm i).1 k:ℤ):J)<=h*((z k:J)+1);rcases hs.2.1 _ (miom _ hi) k with a | a
 . rw[a];exact⟨le_rfl,by nlinarith⟩
 . rw[a];push_cast;exact⟨by nlinarith,le_rfl⟩
lemma r4 {N:ℕ}(Q:Fs (Fin N->ℤ))(h:J)(f:0 < h) :
  (fC Q h f).cr=⋃z∈Q,gC h z:=by
 apply Set.Subset.antisymm
 . rintro x r;rcases miU2.mp r with ⟨e,o,g⟩;rcases (mfl.mp o).2 with ⟨z,d,hs⟩;exact miU2.mpr ⟨z,d,r3 f hs g⟩
 . rintro x r;rcases miU2.mp r with ⟨z,d,p⟩;obtain⟨s,hs,_,q⟩:=q8 f p;let V:=q6 Q;let n:Fin V.card≃V:=V.equivFin.symm;have b:∀w∈s,w∈V:=fun w l=>(by refine mbu.mpr ⟨z,d,mim.mpr ⟨fun k=>decide (w k=z k+1),mu _,funext fun k=>?_⟩⟩;rcases hs.2.1 w l k with t | t <;> simp[t]);let e:Fs (Fin V.card):=s.attach.image fun w=>n.symm ⟨w.1,b w.1 w.2⟩
   have a:e.image (fun i=>(n i).1)=s:=by
    ext w;simp only[e,mim,mem_attach,true_and,Subtype.exists];constructor
    . rintro⟨_,⟨u,hu,rfl⟩,rfl⟩;simp[hu]
    . intro l;exact⟨n.symm ⟨w,b w l⟩,⟨w,l,rfl⟩,by simp⟩
   have c:e∈(fC Q h f).sx :=mfl.mpr ⟨mu _,z,d,a ▸ hs⟩;refine miU2.mpr ⟨e,c,?_⟩
   have j:(fC Q h f).pos '' (e:Set (Fin V.card)) =
     (fun (w:Fin N->ℤ) k=>h*(w k:J)) '' (s:Set (Fin N->ℤ)):=by
    ext y;simp only[Set.mem_image,mem_coe,<-a,mim];constructor
    . rintro⟨i,hi,rfl⟩;exact⟨(n i).1,⟨i,hi,rfl⟩,rfl⟩
    . rintro⟨w,⟨i,hi,rfl⟩,rfl⟩;exact⟨i,hi,rfl⟩
   change x∈convexHull J ((fC Q h f).pos '' (e:Set (Fin V.card)));rw[j];exact q
lemma r5 {N:ℕ}(Q:Fs (Fin N->ℤ))(h:J)(b:0 < h){c:Fs (Fin (fC Q h b).nV)}(d:c∈(fC Q h b).sx){x y:Fin N->J}(i:x∈(fC Q h b).gm c)(g:y∈(fC Q h b).gm c) :
  dist x y<=h:=by
 rcases (mfl.mp d).2 with ⟨z,_,hs⟩;have a:(fC Q h b).gm c⊆gC h z :=r3 b hs;have f:=a i;have e:=a g;rw[dist_pi_le_iff b.le];intro k;rw[Real.dist_eq,abs_le];have ⟨lx,ux⟩:=f k;have ⟨ly,uy⟩:=e k;constructor <;> linarith
def r6 {N:ℕ}(Q:Fs (Fin N->ℤ))(m:ℕ):Fs (Fin N->ℤ) :=Q.biUnion fun z=>univ.image fun a:Fin N->Fin m=>fun k=>(m:ℤ)*z k+(a k).val
lemma r7 {N:ℕ}(Q:Fs (Fin N->ℤ))(h:J)(Y:0 < h)(m:ℕ)(hm:0 < m) :
  let K:=fC Q h Y;let K':=fC (r6 Q m) (h/m) (div_pos Y (Nat.cast_pos.mpr hm))
  ∀σ∈K.sx,
   (⋃τ∈K'.sx.filter (fun τ=>K'.gm τ⊆K.gm σ),K'.gm τ)=K.gm σ:=by
 intro K K' σ z3;apply Set.Subset.antisymm
 . rintro x hx;rcases miU2.mp hx with ⟨τ,h4,y4⟩;exact (mfl.mp h4).2 y4
 . intro x r1;rcases (mfl.mp z3).2 with ⟨z,z4,hs⟩;let V:=q6 Q;let eV:Fin V.card≃V:=V.equivFin.symm;let c:Fin K.nV->(Fin N->ℤ):=fun i=>(eV i).1;have f:Function.Injective c:=fun i j z6=>eV.injective (se z6);have h5:x∈gC h z:=r3 Y hs r1;have d:(0:J) < (m:J):=Nat.cast_pos.mpr hm;have h7:0 < h/(m:J):=div_pos Y d
   have i0:∀k:Fin N,∃a:Fin m,(h/(m:J))*(((m:ℤ)*z k+(a.val:ℤ):ℤ):J)<=x k/\
     x k<=(h/(m:J))*((((m:ℤ)*z k+(a.val:ℤ):ℤ):J)+1):=by
    intro k;have ⟨hlo,hhi⟩:=h5 k;let u:J:=(m:J)*(x k/h-(z k:J));have y9:0<=u:=mNn d.le (sub_nonneg.mpr ((le_div_iff₀ Y).mpr (by linarith)));have z5:u<=(m:J):=(by have:x k/h-(z k:J)<=1:=(by rw[sub_le_iff_le_add,div_le_iff₀ Y];linarith);nlinarith)
    by_cases R:u=(m:J)
    . refine⟨⟨m-1,by omega⟩,?_,?_⟩
      . have X:((m-1:ℕ):J)=(m:J)-1:=(by rw[Nat.cast_sub hm];simp);push_cast;rw[X];have y0:x k=h*((z k:J)+1):=(by dsimp only[u] at R;field_simp[Y.ne',d.ne'] at R ⊢;linarith);rw[y0];field_simp[d.ne'];nlinarith
      . have X:((m-1:ℕ):J)=(m:J)-1:=(by rw[Nat.cast_sub hm];simp);push_cast;rw[X];have y0:x k=h*((z k:J)+1):=(by dsimp only[u] at R;field_simp[Y.ne',d.ne'] at R ⊢;linarith);rw[y0];field_simp[d.ne'];linarith
    . have u0:u < (m:J):=lt_of_le_of_ne z5 R;let p:ℕ:=Nat.floor u;have x9:p < m:=(Nat.floor_lt y9).mpr u0;refine⟨⟨p,x9⟩,?_,?_⟩
      . have X:(p:J)<=u:=Nat.floor_le y9;push_cast;dsimp only[u] at X;have h2:(p:J)*h<=(m:J)*x k-(m:J)*h*(z k:J):=(by have:=mlr X Y.le;field_simp[Y.ne'] at this;linarith);rw[div_mul_eq_mul_div,div_le_iff₀ d];linarith
      . have X:u<=(p:J)+1:=(Nat.lt_floor_add_one u).le;push_cast;dsimp only[u] at X;have h2:(m:J)*x k-(m:J)*h*(z k:J)<=((p:J)+1)*h:=(by have:=mlr X Y.le;field_simp[Y.ne'] at this;linarith);rw[div_mul_eq_mul_div,le_div_iff₀ d];linarith
   let a:Fin N->Fin m:=fun k=>cc (i0 k);let z':Fin N->ℤ:=fun k=>(m:ℤ)*z k+(a k).val;have P:z'∈r6 Q m :=mbu.mpr ⟨z,z4,mim.mpr ⟨a,mu _,rfl⟩⟩;have Z:x∈gC (h/(m:J)) z':=fun k=>ccs (i0 k);obtain⟨s',z0,U,y5⟩:=q8 h7 Z;let V':=q6 (r6 Q m);let W:Fin V'.card≃V':=V'.equivFin.symm;have q:∀u∈s',u∈V':=fun u hu=>(by refine mbu.mpr ⟨z',P,mim.mpr ⟨fun k=>decide (u k=z' k+1),mu _,funext fun k=>?_⟩⟩;rcases z0.2.1 u hu k with X | X <;> simp[X]);let τ:Fs (Fin V'.card):=s'.attach.image fun u=>W.symm ⟨u.1,q u.1 u.2⟩
   have s:τ.image (fun i=>(W i).1)=s':=by
    ext u;simp only[τ,mim,mem_attach,true_and,Subtype.exists];constructor
    . rintro⟨_,⟨v,hv,rfl⟩,rfl⟩;simp[hv]
    . intro hu;exact⟨W.symm ⟨u,q u hu⟩,⟨u,hu,rfl⟩,by simp⟩
   have h3:τ∈K'.sx :=mfl.mpr ⟨mu _,z',P,s ▸ z0⟩
   have f1:∃ (o:Fs (Fin N->ℤ)) (w:(Fin N->ℤ)->J),o⊆σ.image c/\q0 z o/\(∀v∈o,0 < w v)/\(∑v∈o,w v=1)/\
     (∑v∈o,w v•(fun k=>(v k:J))=fun k=>x k/h):=by
    obtain⟨g,w0,e,h6,n,c0⟩ :=q7 K.pos σ r1;have G:g.Nonempty:=(by by_contra h0;rw[not_nonempty_iff_eq_empty] at h0;rw[h0,sum_empty] at n;norm_num at n);let w:(Fin N->ℤ)->J:=fun v=>if hv:∃i∈g,c i=v then w0 (cc hv) else 0
    refine⟨g.image c,w,fisi e,⟨G.image _,fun v hv=>hs.2.1 v (fisi e hv),fun y3 t0 y2 r2=>hs.2.2 y3 (fisi e t0) y2 (fisi e r2)⟩,
     fun v hv=>by
      rcases mim.mp hv with ⟨i,hi,rfl⟩;have T:∃j∈g,c j=c i:=⟨i,hi,rfl⟩;dsimp only[w];rw[dif_pos T]
      exact h6 _ (ccs T).1,
     by
      rw[sum_image (fun a _ b _ y1=>f y1),<-n];apply fsc0;intro i hi;have T:∃j∈g,c j=c i:=⟨i,hi,rfl⟩
      dsimp only[w];rw[dif_pos T,f (ccs T).2],
     by
      rw[sum_image (fun a _ b _ y1=>f y1)];funext k;have X:=congr_fun c0 k;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at X ⊢;rw[<-X,sum_div];apply fsc0;intro i hi;have T:∃j∈g,c j=c i:=⟨i,hi,rfl⟩;dsimp only[w];rw[dif_pos T,f (ccs T).2];change w0 i*(c i k:J)=w0 i*(h*(c i k:J))/h;field_simp[Y.ne']⟩
   obtain⟨o,w,L,F,p0,i2,i1⟩:=f1
   have f2:K'.gm τ⊆K.gm σ:=by
    refine convexHull_min ?_ (convex_convexHull J _);rintro _ ⟨i,hi,rfl⟩;have p2:(W i).1∈s':=s ▸ miom _ hi;obtain⟨t,⟨z8,z7⟩,u1⟩:=U (W i).1 p2
    have r0:(K'.pos i:Fin N->J) =
      ∑r:Fin m,((m:J)⁻¹)•(fun k=>h*((p9 (fun l=>x l/h) ((t+(r.val:J))/(m:J)) k:ℤ):J)):=by
     funext k;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul];change (h/(m:J))*(((W i).1 k:ℤ):J)=_;rw[u1];change (h/(m:J))*((Int.ceil (x k/(h/(m:J))-t):ℤ):J)=_;have y8:x k/(h/(m:J))-t=(m:J)*(x k/h-t/(m:J)):=(by field_simp[Y.ne',d.ne']);rw[y8,q1 (x k/h-t/(m:J)) m hm];push_cast;rw[mul_sum];apply fsc0;intro r _
     have f0:x k/h-t/(m:J)-(r.val:J)/(m:J) =
       x k/h-(t+(r.val:J))/(m:J):=by ring
     dsimp only[p9];rw[f0];ring
    rw[r0];refine (convex_convexHull J _).sum_mem (fun r _=>by positivity) (by rw[sCo,cUn,ccf,nsmul_eq_mul];exact mul_inv_cancel₀ d.ne') ?_;intro r _;have y7:0 < (t+(r.val:J))/(m:J):=(by positivity);have y6:(t+(r.val:J))/(m:J) < 1:=(by rw[div_lt_one d];have z2:(r.val:J)+1<=(m:J):=(by exact_mod_cast r.isLt);linarith);obtain⟨v,hv,z1⟩:=q3 F p0 i2 y7 y6;rw[i1] at z1;rw[z1];have p1:v∈σ.image c:=L hv;rcases mim.mp p1 with ⟨j,hj,rfl⟩;exact sch J _ ⟨j,hj,rfl⟩
   refine miU2.mpr ⟨τ,mfl.mpr ⟨h3,f2⟩,?_⟩
   have v0:K'.pos '' (τ:Set (Fin V'.card)) =
     (fun (u:Fin N->ℤ) k=>(h/(m:J))*(u k:J)) '' (s':Set (Fin N->ℤ)):=by
    ext y;simp only[Set.mem_image,mem_coe,<-s,mim];constructor
    . rintro⟨i,hi,rfl⟩;exact⟨(W i).1,⟨i,hi,rfl⟩,rfl⟩
    . rintro⟨u,⟨i,hi,rfl⟩,rfl⟩;exact⟨i,hi,rfl⟩
   change x∈convexHull J (K'.pos '' (τ:Set (Fin V'.card)));rw[v0];exact y5
lemma r8 {p:ℕ}(Q:Fs (Fin (p+1)->ℤ))(x:J)(hh:0 < x)(Y:(fC Q x hh).Sp (p+1))(z:Fin (p+1)->ℤ)(hs:q0 z (Y.1.image (fun i=>((q6 Q).equivFin.symm i).1))) :
  let c:Fin (q6 Q).card->(Fin (p+1)->ℤ) :=
   fun i=>((q6 Q).equivFin.symm i).1
  (z∈Y.1.image c)/\
  (∀u∈Y.1.image c,z<=u/\u<=fun k=>z k+1)/\
  (∀r:Fin (p+2),∃! u∈Y.1.image c,∑k:Fin (p+1),(u k-z k)=(r.val:ℤ)):=by
 intro c;have t:Function.Injective c:=fun i j h7 =>(q6 Q).equivFin.symm.injective (se h7);let S:=Y.1.image c;have U:S.card=p+2:=(by have hc:S.card=Y.1.card:=Finset.card_image_of_injective (s:=(Y.1:Fs (Fin (q6 Q).card))) t;rw[hc,Y.2.2]);let V:(Fin (p+1)->ℤ)->ℕ:=fun u=>(univ.filter (fun k=>u k=z k+1)).card;have g:∀u∈S,∑k:Fin (p+1),(u k-z k)=(V u:ℤ):=(by intro u hu;have X:∀k:Fin (p+1),u k-z k=if u k=z k+1 then (1:ℤ) else 0:=fun k=>(by rcases hs.2.1 u hu k with h | h <;> simp[h]);simp_rw[X];rw[sum_ite,sCo,sum_const_zero,az,nsmul_eq_mul,mO])
 have o:Set.InjOn V (S:Set (Fin (p+1)->ℤ)):=by
  intro b f a e h6;rcases hs.2.2 b f a e with w | w
  . by_contra hne
    have f0:∃k,b k < a k:=by
     by_contra hall;push Not at hall
     exact hne (funext fun k=>lA (w k) (hall k))
    rcases f0 with ⟨d,Z⟩
    have G:univ.filter (fun k=>b k=z k+1) ⊂
      univ.filter (fun k=>a k=z k+1):=by
     rw[Finset.ssubset_iff_subset_ne];refine⟨fun k h=>?_,fun L=>?_⟩
     . simp only[mfl,mu,true_and] at h ⊢;have X:b k<=a k:=w k;rcases hs.2.1 a e k with W | W <;> omega
     . have y:d∈univ.filter (fun k=>a k=z k+1):=(by simp only[mfl,mu,true_and];rcases hs.2.1 b f d with X | X <;> rcases hs.2.1 a e d with W | W <;> omega);rw[<-L] at y;simp only[mfl,mu,true_and] at y;rcases hs.2.1 a e d with W | W <;> omega
    exact absurd h6 (ne_of_lt (card_lt_card G))
  . by_contra hne
    have f0:∃k,a k < b k:=by
     by_contra hall;push Not at hall
     exact hne (funext fun k=>lA (hall k) (w k))
    rcases f0 with ⟨d,Z⟩
    have G:univ.filter (fun k=>a k=z k+1) ⊂
      univ.filter (fun k=>b k=z k+1):=by
     rw[Finset.ssubset_iff_subset_ne];refine⟨fun k h=>?_,fun L=>?_⟩
     . simp only[mfl,mu,true_and] at h ⊢;have X:a k<=b k:=w k;rcases hs.2.1 b f k with W | W <;> omega
     . have F:d∈univ.filter (fun k=>b k=z k+1):=(by simp only[mfl,mu,true_and];rcases hs.2.1 b f d with X | X <;> rcases hs.2.1 a e d with W | W <;> omega);rw[<-L] at F;simp only[mfl,mu,true_and] at F;rcases hs.2.1 b f d with X | X <;> omega
    exact absurd h6.symm (ne_of_lt (card_lt_card G))
 have q:S.image V=frg (p+2):=by
  apply Finset.eq_of_subset_of_card_le
  . intro n hn;rcases mim.mp hn with ⟨u,_,rfl⟩;rw[mRg]
    have w:V u<=p+1:=by
     calc V u<=(univ:Fs (Fin (p+1))).card:=Finset.card_filter_le _ _
       _=p+1:=ccf _
    omega
  . rw[card_range,Finset.card_image_of_injOn o,U]
 have v:∀r:Fin (p+2),∃! u∈S,∑k:Fin (p+1),(u k-z k)=(r.val:ℤ):=(by intro r;have R:r.val∈S.image V:=(by rw[q,mRg];exact r.isLt);rcases mim.mp R with ⟨u,hu,h3⟩;refine⟨u,⟨hu,(g u hu).trans (by exact_mod_cast h3)⟩,?_⟩;rintro u' ⟨h4,h0⟩;apply o h4 hu;have:(V u':ℤ)=(V u:ℤ):=(by rw[<-g u' h4,h0,<-h3]);omega)
 refine⟨?_,fun u hu=>⟨fun k=>by rcases hs.2.1 u hu k with h | h <;> [exact h ▸ le_rfl;exact h ▸ le_add_one le_rfl],
   fun k=>by change u k<=z k+1;rcases hs.2.1 u hu k with h | h <;> [exact h ▸ le_add_one le_rfl;exact h ▸ le_rfl]⟩,v⟩
 obtain⟨u0,⟨c0,f2⟩,_⟩:=v 0;simp only[val_zero,Nat.cast_zero] at f2
 have P:u0=z:=by
  funext k;have f1:V u0=0:=(by have:=g u0 c0;omega);have T:univ.filter (fun l=>u0 l=z l+1)=∅:=card_eq_zero.mp f1;have h5:k∉univ.filter (fun l=>u0 l=z l+1):=(by rw[T];simp);simp only[mfl,mu,true_and] at h5;rcases hs.2.1 u0 c0 k with h | h
  . exact h
  . exact (h5 h).elim
 exact P ▸ c0
lemma r9 {b d:Type*}[DecidableEq b][DecidableEq d](f:b->d)(a:b)(s:Fs b) :
  (insert a s).image f=insert (f a) (s.image f):=by
 ext u;simp only[mim,mIs];constructor
 . rintro⟨v,rfl | c,rfl⟩
   . exact Or.inl rfl
   . exact Or.inr ⟨v,c,rfl⟩
 . rintro (rfl | ⟨v,c,rfl⟩)
   . exact⟨a,Or.inl rfl,rfl⟩
   . exact⟨v,Or.inr c,rfl⟩
lemma s1 {y:ℕ}(Q:Fs (Fin (y+1)->ℤ))(o:J)(hh:0 < o){d:Fin (y+1)->ℤ}(z9:d∈Q)(P:∀z∈Q,z 0<=d 0)(c:(fC Q o hh).ch.obj (y+1))(hc:(fC Q o hh).ch.d y c=0)(f:(fC Q o hh).Sp (y+1))(hs:q0 d (f.1.image (fun i=>((q6 Q).equivFin.symm i).1)))(w0:((f.1.image (fun i=>((q6 Q).equivFin.symm i).1)).filter (fun u=>u 0=d 0)).card=1) :
  c f=0:=by
 let K:=fC Q o hh;let V:=q6 Q;let eV:Fin V.card≃V:=V.equivFin.symm;let b:Fin V.card->(Fin (y+1)->ℤ):=fun i=>(eV i).1;have t:Function.Injective b:=fun i j hq=>eV.injective (se hq);obtain⟨Y,_,c0⟩:=r8 Q o hh f d hs
 have h3:∃U:Fin (y+2),b (K.vt f U)=d:=by
  rcases mim.mp Y with ⟨v,hv,T⟩
  have y4:Surjective (fun j:Fin (y+2)=>(⟨K.vt f j,K.vE f j⟩:f.1)) :=((fbic _).mpr ⟨fun hy hx hj=>(K.vM f).injective (ca val hj),
     by rw[ccf,card_coe,f.2.2]⟩).2
  obtain⟨j,hj⟩:=y4 ⟨v,hv⟩;have ho:K.vt f j=v:=ca val hj;exact⟨j,by dsimp only[b];rw[ho];exact T⟩
 rcases h3 with ⟨U,y0⟩;let G:K.Sp y:=K.fc f U
 have p0:∀ (q:K.Sp (y+1)) (j:Fin (y+2)),K.fc q j=G->q=f:=by
  intro q j p1;rcases (mfl.mp q.2.1).2 with ⟨z',z3,hg⟩;obtain⟨u0,r,_⟩:=r8 Q o hh q z' hg
  have L:∀u∈G.1.image b,u 0=d 0+1:=by
   intro u hu;rcases mim.mp hu with ⟨v,hv,rfl⟩;rcases mer.mp hv with ⟨p,y1⟩;have x9:b v≠d:=fun h=>p (t (h.trans y0.symm))
   have h7:b v 0≠d 0:=by
    intro h0;have y7:d∈(f.1.image b).filter (fun u=>u 0=d 0) :=mfl.mpr ⟨Y,rfl⟩;have y6:b v∈(f.1.image b).filter (fun u=>u 0=d 0) :=mfl.mpr ⟨miom _ y1,h0⟩
    have r0:({d,b v}:Fs _)⊆(f.1.image b).filter (fun u=>u 0=d 0):=by
     intro a ha;rcases mIs.mp ha with rfl | hw
     . exact y7
     . rw[mSg.mp hw];exact y6
    have hb:({d,b v}:Fs _).card=2:=Finset.card_pair x9.symm;have z8:=card_le_card r0;have hrc:((f.1.image b).filter (fun u=>u 0=d 0)).card=1:=(by convert w0);omega
   rcases hs.2.1 (b v) (miom _ y1) 0 with h | h
   . exact (h7 h).elim
   . exact h
  obtain⟨e,⟨F,h6⟩,_⟩:=c0 (Fin.last (y+1));simp only[Fin.val_last] at h6
  have n:e=fun k=>d k+1:=by
   funext k
   by_contra p
   have qa:e k-d k=0:=(by rcases hs.2.1 e F k with hk | hk;omega;exact (p hk).elim)
   have z1:∑l:Fin (y+1),(e l-d l) < y+1:=by
    have W:∀l:Fin (y+1),e l-d l<=1:=fun l=>by rcases hs.2.1 e F l with hl | hl <;> omega
    have h2:=sum_lt_sum (fun l _=>W l) ⟨k,mu k,by omega⟩;simpa using h2
   omega
  have x:e∈G.1.image b:=(by rcases mim.mp F with ⟨v,hv,T⟩;have p:v≠K.vt f U:=fun h=>(by have W:=T.symm.trans ((ca b h).trans y0);have h0:=congr_fun W 0;rw[n] at h0;dsimp only at h0;omega);exact mim.mpr ⟨v,mer.mpr ⟨p,hv⟩,T⟩);have s:G.1⊆q.1:=p1 ▸ erase_subset _ _;have g:e∈q.1.image b:=fisi s x;have z0:z' 0<=d 0:=P z' z3;have h5:z' 0=d 0:=(by have y2:e 0<=z' 0+1:=(r e g).2 0;rw[n] at y2;dsimp only at y2;omega)
  have h4:z'∉G.1.image b:=fun h=>by have:=L z' h;omega
  obtain⟨u1,⟨y9,r1⟩,_⟩:=c0 ⟨1,by omega⟩;dsimp only at r1;have w:u1∈G.1.image b:=(by rcases mim.mp y9 with ⟨v,hv,T⟩;have p:v≠K.vt f U:=fun h=>(by have W:=T.symm.trans ((ca b h).trans y0);rw[W] at r1;simp at r1);exact mim.mpr ⟨v,mer.mpr ⟨p,hv⟩,T⟩)
  have v0:∀k:Fin (y+1),k≠0->u1 k=d k:=by
   intro k hk;have y3:u1 0=d 0+1:=L u1 w
   by_contra p
   have hf:u1 k=d k+1:=(hs.2.1 u1 y9 k).resolve_left p;have z2:2<=∑l:Fin (y+1),(u1 l-d l):=(by have r0:({0,k}:Fs (Fin (y+1)))⊆univ:=Finset.subset_univ _;have z8:=Finset.sum_le_sum_of_subset_of_nonneg r0 (fun l _ _=>by rcases hs.2.1 u1 y9 l with hl | hl <;> [exact sub_nonneg.mpr hl.ge;exact sub_nonneg.mpr (by rw[hl];exact le_add_one le_rfl)]);rw[Finset.sum_pair hk.symm,y3,hf] at z8;omega);omega
  have Z:z'=d:=by
   funext k
   by_cases hk:k=0
   . exact hk ▸ h5
   . have W:z' k<=u1 k:=(r u1 (fisi s w)).1 k;have h2:e k<=z' k+1:=(r e g).2 k;rw[v0 k hk] at W;rw[n] at h2;dsimp only at h2;omega
  have i1:q.1.image b=f.1.image b:=by
   have f2:insert (K.vt q j) G.1=q.1:=(by rw[<-p1];exact insert_erase (K.vE q j));have X:q.1.image b=insert (b (K.vt q j)) (G.1.image b):=(by rw[<-f2];exact r9 b (K.vt q j) G.1);have f1:insert (K.vt f U) G.1=f.1:=insert_erase (K.vE f U);have t0:f.1.image b=insert d (G.1.image b):=(by rw[<-f1,<-y0];exact r9 b (K.vt f U) G.1)
   have z4:b (K.vt q j)=d:=by
    have f0:d∈insert (b (K.vt q j)) (G.1.image b):=(by rw[<-X,<-Z];exact u0);rcases mIs.mp f0 with W | W
    . exact W.symm
    . exact (h4 (Z ▸ W)).elim
   rw[X,z4,t0]
  apply se;exact Finset.image_injective t i1
 have i2:(K.ch.d y c) G=0:=(by rw[hc,Finsupp.zero_apply]);have z5:c=∑q∈c.support,c q•single q 1:=(by ext q;by_cases W:c q=0 <;> simp[W,fsa])
 have y8:(K.ch.d y c) G=(-1:Q0)^U.val*c f:=by
  conv_lhs=>rw[z5]
  rw[mS,finsetSum_apply]
  by_cases p2:f∈c.support
  . rw[sum_eq_single f]
    . rw[ms,o2,Finsupp.smul_apply,finsetSum_apply,sum_eq_single U]
      . rw[Finsupp.smul_apply,sEs,smul_eq_mul,smul_eq_mul,mO,mul_comm]
      . intro j _ z6;have p:K.fc f j≠G:=fun r2=>(by have W:(K.fc f j).1=(K.fc f U).1:=ca val r2;have f0:K.vt f U∈(K.fc f j).1 :=mer.mpr ⟨(K.vM f).injective.ne z6.symm,K.vE f U⟩;rw[W] at f0;exact (mer.mp f0).1 rfl);rw[Finsupp.smul_apply,Finsupp.single_eq_of_ne p.symm,smul_zero]
      . intro z7;exact absurd (mu U) z7
    . intro q _ R;rw[ms,o2,Finsupp.smul_apply,finsetSum_apply,sum_eq_zero,smul_zero];intro j _;have p:K.fc q j≠G:=fun r2=>R (p0 q j r2);rw[Finsupp.smul_apply,Finsupp.single_eq_of_ne p.symm,smul_zero]
    . intro h';exact absurd p2 h'
  . have hr:c f=0:=nMs.mp p2;rw[hr,mZ];apply sum_eq_zero;intro q hd;have R:q≠f:=fun h=>p2 (h ▸ hd);rw[ms,o2,Finsupp.smul_apply,finsetSum_apply,sum_eq_zero,smul_zero];intro j _;have p:K.fc q j≠G:=fun r2=>R (p0 q j r2);rw[Finsupp.smul_apply,Finsupp.single_eq_of_ne p.symm,smul_zero]
 rw[y8] at i2;have y5:(-1:Q0)^U.val≠0:=pow_ne_zero _ (by norm_num);exact (mul_eq_zero.mp i2).resolve_left y5
lemma s2 {o:ℕ}(Q:Fs (Fin (o+1)->ℤ))(R:J)(hh:0 < R){e:Fin (o+1)->ℤ}(z7:e∈Q)(c:(fC Q R hh).ch.obj (o+1))(hc:(fC Q R hh).ch.d o c=0)(r:ℕ)(wn:∀p:(fC Q R hh).Sp (o+1),q0 e (p.1.image (fun i=>((q6 Q).equivFin.symm i).1))->((p.1.image (fun i=>((q6 Q).equivFin.symm i).1)).filter (fun u=>u 0=e 0)).card=r+1->c p=0)(p:(fC Q R hh).Sp (o+1))(hs:q0 e (p.1.image (fun i=>((q6 Q).equivFin.symm i).1)))(h7:((p.1.image (fun i=>((q6 Q).equivFin.symm i).1)).filter (fun u=>u 0=e 0)).card=r+2) :
  c p=0:=by
 let K:=fC Q R hh;let V:=q6 Q;let eV:Fin V.card≃V:=V.equivFin.symm;let d:Fin V.card->(Fin (o+1)->ℤ):=fun i=>(eV i).1;have q:Function.Injective d:=fun i j ws=>eV.injective (se ws);obtain⟨qw,_,g⟩:=r8 Q R hh p e hs;obtain⟨L,⟨h5,qg⟩,_⟩:=g (Fin.last (o+1));simp only[Fin.val_last] at qg
 have i0:L=fun k=>e k+1:=by
  funext k;by_contra P
  have T:∀l:Fin (o+1),L l-e l<=1:=fun l=>by rcases hs.2.1 L h5 l with hl | hl <;> omega
  have h2:=sum_lt_sum (fun l _=>T l) ⟨k,mu k,by rcases hs.2.1 L h5 k with hk | hk <;> [omega;exact (P hk).elim]⟩;have ww:∑l:Fin (o+1),(L l-e l) < (o+1:ℤ):=(by simpa using h2);omega
 have wl:r+2 < o+2:=(by have qh:L∉(p.1.image d).filter (fun u=>u 0=e 0):=(by simp only[mfl,i0];omega);have qd:L∈p.1.image d:=(by convert h5);have vo:(p.1.image d).filter (fun u=>u 0=e 0) ⊂ p.1.image d :=Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun h=>qh (h.symm ▸ qd)⟩;have y5:=card_lt_card vo;have va:(p.1.image d).card=p.1.card :=Finset.card_image_of_injective (s:=(p.1:Fs (Fin V.card))) q;have hrc:((p.1.image d).filter (fun u=>u 0=e 0)).card=r+2:=(by convert h7);rw[va,p.2.2,hrc] at y5;omega);obtain⟨U,⟨z6,hg⟩,_⟩:=g ⟨r,by omega⟩;obtain⟨y,⟨Y,t⟩,_⟩:=g ⟨r+1,by omega⟩;obtain⟨F,⟨u0,p0⟩,_⟩:=g ⟨r+2,by omega⟩;dsimp only at hg t p0
 have z:∀ (a b:Fin (o+2)) (ua ub:Fin (o+1)->ℤ),ua∈p.1.image d->ub∈p.1.image d->∑k,(ua k-e k)=(a.val:ℤ)->∑k,(ub k-e k)=(b.val:ℤ)->
   a<=b->ua<=ub:=by
  intro a b ua ub wp wo ha hb wv;rcases hs.2.2 ua wp ub wo with h3 | vr
  . exact h3
  . have vx:∑k,(ub k-e k)<=∑k,(ua k-e k) :=sLs fun k _=>sub_le_sub_right (vr k) _;have qa:ua=ub:=(by funext k;by_contra P;have y5:∑l:Fin (o+1),(ub l-e l) < ∑l:Fin (o+1),(ua l-e l) :=sum_lt_sum (fun l _=>sub_le_sub_right (vr l) (e l)) ⟨k,mu k,sub_lt_sub_right (lt_of_le_of_ne (vr k) (Ne.symm P)) (e k)⟩;omega);exact qa ▸ le_rfl
 have h4:y 0=e 0:=by
  by_contra P
  have vv:y 0=e 0+1:=(hs.2.1 y Y 0).resolve_left P
  have qe:(p.1.image d).filter (fun u=>u 0=e 0) ⊆
    (frg (r+1)).attach.image (fun j=>cc (g ⟨j.1,by have:=mRg.mp j.2;omega⟩)):=by
   intro u hu;rcases mfl.mp hu with ⟨z5,qs⟩
   have qi:¬ y<=u:=fun h3=>by have h0:y 0<=u 0:=h3 0;omega
   have vl:u<=y:=(hs.2.2 u z5 y Y).resolve_right qi;have wg:∑k,(u k-e k) < (r+1:ℤ):=(by have y5:∑l:Fin (o+1),(u l-e l) < ∑l:Fin (o+1),(y l-e l) :=sum_lt_sum (fun l _=>sub_le_sub_right (vl l) (e l)) ⟨0,mu 0,by omega⟩;rw[t] at y5;push_cast at y5;exact y5)
   have hd:0<=∑k,(u k-e k) :=
    sum_nonneg fun l _=>by rcases hs.2.1 u z5 l with hl | hl <;> [exact sub_nonneg.mpr hl.ge;exact sub_nonneg.mpr (by rw[hl];exact le_add_one le_rfl)]
   let jn:ℕ:=(∑k,(u k-e k)).toNat;have qz:jn < r+1:=(by omega);refine mim.mpr ⟨⟨jn,mRg.mpr qz⟩,mem_attach _ _,?_⟩;symm;exact (g ⟨jn,by omega⟩).unique ⟨z5,by dsimp;omega⟩ (ccs (g ⟨jn,by omega⟩)).1
  have h3:=card_le_card qe;have wa:=Finset.card_image_le (s:=(frg (r+1)).attach) (f:=fun j:{x // x∈frg (r+1)} =>cc (g ⟨j.1,by have:=mRg.mp j.2;omega⟩));rw[card_attach,card_range] at wa;have hrc:((p.1.image d).filter (fun u=>u 0=e 0)).card=r+2:=(by convert h7);omega
 have f1:U 0=e 0:=(by have h3:=z ⟨r,by omega⟩ ⟨r+1,by omega⟩ U y z6 Y hg t (by simp);have h0:U 0<=y 0:=h3 0;rcases hs.2.1 U z6 0 with T | T <;> omega)
 have z8:F 0=e 0+1:=by
  by_contra P
  have vs:F 0=e 0:=(hs.2.1 F u0 0).resolve_right P
  have qf:(frg (r+3)).attach.image (fun j=>cc (g ⟨j.1,by have:=mRg.mp j.2;omega⟩)) ⊆
    (p.1.image d).filter (fun u=>u 0=e 0):=by
   intro u hu;rcases mim.mp hu with ⟨⟨jn,vc⟩,_,rfl⟩;have x9:=(ccs (g ⟨jn,by have:=mRg.mp vc;omega⟩)).1;refine mfl.mpr ⟨by convert x9.1,?_⟩;have h3:=z ⟨jn,by have:=mRg.mp vc;omega⟩ ⟨r+2,by omega⟩ _ F (by convert x9.1) (by convert u0) x9.2 p0 (by rw[le_iff_val_le_val];simp;have:=mRg.mp vc;omega);have h0:cc (g ⟨jn,by have:=mRg.mp vc;omega⟩) 0<=F 0:=h3 0;rcases hs.2.1 _ x9.1 0 with T | T <;> omega
  have wc:Function.Injective (fun j:{x // x∈frg (r+3)} =>
    cc (g ⟨j.1,by have:=mRg.mp j.2;omega⟩)):=by
   intro qn qm qa;have T:=(ccs (g ⟨qn.1,by have:=mRg.mp qn.2;omega⟩)).1.2;have h2:=(ccs (g ⟨qm.1,by have:=mRg.mp qm.2;omega⟩)).1.2;dsimp only at T h2 qa;rw[qa] at T;exact se (by omega)
  have h3:=card_le_card qf;have hrc:((p.1.image d).filter (fun u=>u 0=e 0)).card=r+2:=(by convert h7);rw[Finset.card_image_of_injective _ wc,card_attach,card_range,hrc] at h3;omega
 let n:Fin (o+1)->ℤ:=fun k=>if k=0 then e 0+1 else U k
 have r0:n<=F:=by
  have h3:=z ⟨r,by omega⟩ ⟨r+2,by omega⟩ U F z6 u0 hg p0 (by simp);intro k;dsimp only[n];split_ifs with hk
  . rw[hk,z8]
  . exact h3 k
 have u1:U<=n:=by
  intro k;dsimp only[n];split_ifs with hk
  . rw[hk,f1];omega
  . exact le_rfl
 have p2:n≠y:=fun h=>(by have h0:=congr_fun h 0;simp[n,h4] at h0)
 have y2:n∈V:=by
  refine mbu.mpr ⟨e,z7,mim.mpr ⟨fun k=>decide (n k=e k+1),mu _,funext fun k=>?_⟩⟩
  by_cases hk:k=0
  . subst hk;simp[n]
  . simp only[n,hk,ite_false];rcases hs.2.1 U z6 k with T | T <;> simp[T]
 have hx:∃i1:Fin (o+2),d (K.vt p i1)=y:=by
  rcases mim.mp Y with ⟨v,hv,X⟩
  have vn:Surjective (fun j:Fin (o+2)=>(⟨K.vt p j,K.vE p j⟩:p.1)) :=((fbic _).mpr ⟨fun qn qm hj=>(K.vM p).injective (ca val hj),
     by rw[ccf,card_coe,p.2.2]⟩).2
  obtain⟨j,hj⟩:=vn ⟨v,hv⟩;have wr:K.vt p j=v:=ca val hj;exact⟨j,by dsimp only[d];rw[wr];exact X⟩
 rcases hx with ⟨i1,y0⟩;let Z:K.Sp o:=K.fc p i1;let y4:Fin V.card:=eV.symm ⟨n,y2⟩;have r2:d y4=n:=(by simp[d,y4])
 have hr:y4∉Z.1:=by
  intro ho;have hy:n∈p.1.image d:=r2 ▸ miom _ (mem_of_mem_erase ho)
  have z0:∑k:Fin (o+1),(n k-e k)=(r+1:ℤ):=by
   have wm:∑k:Fin (o+1),(n k-e k)-∑k:Fin (o+1),(U k-e k)=1:=by
    rw[<-sSd,sum_eq_single (0:Fin (o+1))]
    . simp[n,f1]
    . intro k _ hk;simp[n,hk]
    . intro h0;exact absurd (mu 0) h0
   omega
  exact p2 ((g ⟨r+1,by omega⟩).unique ⟨hy,by dsimp;push_cast;exact z0⟩ ⟨Y,t⟩)
 have c0:(insert y4 Z.1).image d=insert n (Z.1.image d):=(by rw[<-r2];exact r9 d y4 Z.1)
 have f2:q0 e ((insert y4 Z.1).image d):=by
  rw[c0];refine⟨Finset.insert_nonempty _ _,?_,?_⟩
  . intro u hu k;rcases mIs.mp hu with rfl | wq
    . by_cases hk:k=0
      . subst hk;right;simp[n]
      . dsimp only[n];rw[if_neg hk];exact hs.2.1 U z6 k
    . exact hs.2.1 u (fisi (erase_subset _ _) wq) k
  . intro vf vj ve vi
    have vh:∀u∈Z.1.image d,u<=n\/n<=u:=by
     intro u hu;have W:u∈p.1.image d:=fisi (erase_subset _ _) hu;have vk:u≠y:=(by rcases mim.mp hu with ⟨v,hv,rfl⟩;intro h;exact (mer.mp hv).1 (q (h.trans y0.symm)))
     have hd:0<=∑k,(u k-e k) :=
      sum_nonneg fun l _=>by rcases hs.2.1 u W l with hl | hl <;> [exact sub_nonneg.mpr hl.ge;exact sub_nonneg.mpr (by rw[hl];exact le_add_one le_rfl)]
     have wh:∑k,(u k-e k)<=(o+1:ℤ):=by
      calc ∑k,(u k-e k)<=∑_k:Fin (o+1),(1:ℤ) :=
            sLs fun l _=>by rcases hs.2.1 u W l with hl | hl <;> omega
        _=(o+1:ℤ):=by simp
     let jn:ℕ:=(∑k,(u k-e k)).toNat;have wj:(jn:ℤ)=∑k,(u k-e k):=Int.toNat_of_nonneg hd;have wi:jn≠r+1:=fun h =>vk ((g ⟨r+1,by omega⟩).unique ⟨W,by dsimp;omega⟩ ⟨Y,t⟩)
     by_cases y5:jn<=r
     . left
       exact (z ⟨jn,by omega⟩ ⟨r,by omega⟩ u U W z6 (by dsimp;omega) hg (by rw[le_iff_val_le_val];exact y5)).trans u1
     . right
       exact r0.trans (z ⟨r+2,by omega⟩ ⟨jn,by omega⟩ F u u0 W p0 (by dsimp;omega) (by rw[le_iff_val_le_val];dsimp;omega))
    rcases mIs.mp vj with rfl | T <;> rcases mIs.mp vi with rfl | h2
    . left;exact le_rfl
    . exact (vh ve h2).symm
    . exact vh vf T
    . exact hs.2.2 vf (fisi (erase_subset _ _) T)
       ve (fisi (erase_subset _ _) h2)
 let qq:K.Sp (o+1) :=
  ⟨insert y4 Z.1,mfl.mpr ⟨mu _,e,z7,f2⟩,
   by
    have hc:(insert y4 Z.1).card=Z.1.card+1 :=Finset.card_insert_of_notMem (s:=(Z.1:Fs (Fin V.card))) hr;rw[hc,Z.2.2]⟩
 have y6:((qq.1.image d).filter (fun u=>u 0=e 0)).card=r+1:=by
  have T:(qq.1.image d).filter (fun u=>u 0=e 0) =
    ((p.1.image d).filter (fun u=>u 0=e 0)).erase y:=by
   rw[c0];ext u;simp only[mfl,mIs,mer];constructor
   . rintro⟨rfl | hu,qs⟩
     . simp[n] at qs
     . rcases mim.mp hu with ⟨v,hv,rfl⟩;rcases mer.mp hv with ⟨P,qp⟩;exact⟨fun h=>P (q (h.trans y0.symm)),miom _ qp,qs⟩
   . rintro⟨P,huσ,qs⟩;rcases mim.mp huσ with ⟨v,qp,rfl⟩;refine⟨Or.inr (mim.mpr ⟨v,mer.mpr ⟨fun h=>P (by rw[h,y0]),qp⟩,rfl⟩),qs⟩
  have hrc:((p.1.image d).filter (fun u=>u 0=e 0)).card=r+2:=(by convert h7);rw[T,card_erase_of_mem (mfl.mpr ⟨Y,h4⟩),hrc];omega
 have hf:c qq=0:=wn qq f2 y6
 have vg:∀ (η:K.Sp (o+1)) (j:Fin (o+2)),K.fc η j=Z->η=p\/η=qq:=by
  intro η j ql;rcases (mfl.mp η.2.1).2 with ⟨z',_,we⟩;obtain⟨_,t0,_⟩:=r8 Q R hh η z' we;have G:Z.1⊆η.1:=ql ▸ erase_subset _ _;have y7:e∈Z.1.image d:=(by rcases mim.mp qw with ⟨v,hv,X⟩;have P:v≠K.vt p i1:=fun h=>(by have T:=X.symm.trans ((ca d h).trans y0);rw[<-T] at t;simp at t;omega);exact mim.mpr ⟨v,mer.mpr ⟨P,hv⟩,X⟩);have r1:L∈Z.1.image d:=(by rcases mim.mp h5 with ⟨v,hv,X⟩;have P:v≠K.vt p i1:=fun h=>(by have T:=X.symm.trans ((ca d h).trans y0);rw[<-T] at t;omega);exact mim.mpr ⟨v,mer.mpr ⟨P,hv⟩,X⟩);have qx:z'=e:=(by funext k;have T:z' k<=e k:=(t0 e (fisi G y7)).1 k;have h2:L k<=z' k+1:=(t0 L (fisi G r1)).2 k;rw[i0] at h2;dsimp only at h2;omega);let w:=d (K.vt η j);have f0:w∈η.1.image d:=miom _ (K.vE η j);have y9:U∈Z.1.image d:=(by rcases mim.mp z6 with ⟨v,hv,X⟩;have P:v≠K.vt p i1:=fun h=>(by have T:=X.symm.trans ((ca d h).trans y0);rw[<-T] at t;omega);exact mim.mpr ⟨v,mer.mpr ⟨P,hv⟩,X⟩);have y1:F∈Z.1.image d:=(by rcases mim.mp u0 with ⟨v,hv,X⟩;have P:v≠K.vt p i1:=fun h=>(by have T:=X.symm.trans ((ca d h).trans y0);rw[<-T] at t;omega);exact mim.mpr ⟨v,mer.mpr ⟨P,hv⟩,X⟩);have h6:q0 e (η.1.image d):=qx ▸ we;obtain⟨_,_,z2⟩:=r8 Q R hh η e h6;have qc:insert (K.vt η j) Z.1=η.1:=(by rw[<-ql];exact insert_erase (K.vE η j));have w0:η.1.image d=insert w (Z.1.image d):=(by rw[<-qc];exact r9 d (K.vt η j) Z.1);have wk:∑k:Fin (o+1),(w k-e k)=(r+1:ℤ):=(by obtain⟨z3,⟨z9,i2⟩,_⟩:=z2 ⟨r+1,by omega⟩;dsimp only at i2;have qy:z3∉Z.1.image d:=fun h=>(by have W:=fisi (erase_subset _ _) h;have vm:z3=y:=(g ⟨r+1,by omega⟩).unique ⟨W,i2⟩ ⟨Y,t⟩;rcases mim.mp h with ⟨v,hv,X⟩;exact (mer.mp hv).1 (q (X.trans (vm.trans y0.symm))));rw[w0] at z9;have y3:z3=w:=(mIs.mp z9).resolve_right qy;exact y3 ▸ i2)
  have hw:U<=w:=by
   rcases h6.2.2 U (fisi G y9) w f0 with T | T
   . exact T
   . have:=sLs (s:=univ) fun k _=>sub_le_sub_right (T k) (e k);omega
  have y8:w<=F:=by
   rcases h6.2.2 w f0 F (fisi G y1) with T | T
   . exact T
   . have:=sLs (s:=univ) fun k _=>sub_le_sub_right (T k) (e k);omega
  have hq:w=y\/w=n:=by
   rcases h6.2.1 w f0 0 with qr | qr
   . left
     have vw:∑k∈univ.erase (0:Fin (o+1)),(F k-U k)=1:=by
      have p1:∑k:Fin (o+1),(F k-U k)=2:=by
       have:∑k:Fin (o+1),(F k-U k) =
         ∑k,(F k-e k)-∑k,(U k-e k):=by
        rw[<-sSd];apply fsc0;intro k _;ring
       omega
      rw[<-aSe _ _ (mu (0:Fin (o+1))),z8,f1] at p1;omega
     have vd:∑k∈univ.erase (0:Fin (o+1)),(w k-U k)=1:=by
      have p1:∑k:Fin (o+1),(w k-U k)=1:=by
       have:∑k:Fin (o+1),(w k-U k) =
         ∑k,(w k-e k)-∑k,(U k-e k):=by
        rw[<-sSd];apply fsc0;intro k _;ring
       omega
      rw[<-aSe _ _ (mu (0:Fin (o+1))),qr,f1] at p1;omega
     have qu:∑k∈univ.erase (0:Fin (o+1)),(y k-U k)=1:=by
      have p1:∑k:Fin (o+1),(y k-U k)=1:=by
       have:∑k:Fin (o+1),(y k-U k) =
         ∑k,(y k-e k)-∑k,(U k-e k):=by
        rw[<-sSd];apply fsc0;intro k _;ring
       omega
      rw[<-aSe _ _ (mu (0:Fin (o+1))),h4,f1] at p1;omega
     have v0:=z ⟨r+1,by omega⟩ ⟨r+2,by omega⟩ y F Y u0 t p0 (by simp);funext k
     by_cases hk:k=0
     . rw[hk,qr,h4]
     . have qj:∑l∈univ.erase (0:Fin (o+1)),(F l-w l)=0:=by
        have:∑l∈univ.erase (0:Fin (o+1)),(F l-w l) =∑l∈univ.erase (0:Fin (o+1)),(F l-U l) -
          ∑l∈univ.erase (0:Fin (o+1)),(w l-U l):=by
         rw[<-sSd];apply fsc0;intro l _;ring
        omega
       have z1:∑l∈univ.erase (0:Fin (o+1)),(F l-y l)=0:=by
        have:∑l∈univ.erase (0:Fin (o+1)),(F l-y l) =∑l∈univ.erase (0:Fin (o+1)),(F l-U l) -
          ∑l∈univ.erase (0:Fin (o+1)),(y l-U l):=by
         rw[<-sSd];apply fsc0;intro l _;ring
        omega
       have wf:=(Finset.sum_eq_zero_iff_of_nonneg (fun l _=>sub_nonneg.mpr (y8 l))).mp qj k (mer.mpr ⟨hk,mu k⟩);have vu:=(Finset.sum_eq_zero_iff_of_nonneg (fun l _=>sub_nonneg.mpr (v0 l))).mp z1 k (mer.mpr ⟨hk,mu k⟩);omega
   . right
     have p1:∑k:Fin (o+1),(w k-U k)=1:=by
      have:∑k:Fin (o+1),(w k-U k) =
        ∑k,(w k-e k)-∑k,(U k-e k):=by
       rw[<-sSd];apply fsc0;intro k _;ring
      omega
     rw[<-aSe _ _ (mu (0:Fin (o+1))),qr,f1] at p1;have vz:∑k∈univ.erase (0:Fin (o+1)),(w k-U k)=0:=(by omega);funext k;dsimp only[n]
     split_ifs with hk
     . rw[hk,qr]
     . have wu:=(Finset.sum_eq_zero_iff_of_nonneg (fun l _=>sub_nonneg.mpr (hw l))).mp vz k (mer.mpr ⟨hk,mu k⟩);omega
  rcases hq with y3 | y3
  . left
    apply se;apply Finset.image_injective q;have qb:insert (K.vt p i1) Z.1=p.1:=insert_erase (K.vE p i1);have qv:p.1.image d=insert y (Z.1.image d):=(by rw[<-qb,<-y0];exact r9 d (K.vt p i1) Z.1);rw[w0,y3,qv]
  . right
    apply se;apply Finset.image_injective q;rw[w0,y3];exact c0.symm
 have qk:(K.ch.d o c) Z=0:=(by rw[hc,Finsupp.zero_apply]);have vy:c=∑η∈c.support,c η•single η 1:=(by ext η;by_cases T:c η=0 <;> simp[T,fsa])
 have vq:(K.ch.d o c) Z=(-1:Q0)^i1.val*c p:=by
  conv_lhs=>rw[vy]
  rw[mS,finsetSum_apply]
  by_cases qo:p∈c.support
  . rw[sum_eq_single p]
    . rw[ms,o2,Finsupp.smul_apply,finsetSum_apply,sum_eq_single i1]
      . rw[Finsupp.smul_apply,sEs,smul_eq_mul,smul_eq_mul,mO,mul_comm]
      . intro j _ wb;have P:K.fc p j≠Z:=fun qa=>(by have T:(K.fc p j).1=(K.fc p i1).1:=ca val qa;have ho:K.vt p i1∈(K.fc p j).1 :=mer.mpr ⟨(K.vM p).injective.ne wb.symm,K.vE p i1⟩;rw[T] at ho;exact (mer.mp ho).1 rfl);rw[Finsupp.smul_apply,Finsupp.single_eq_of_ne P.symm,smul_zero]
      . intro wd;exact absurd (mu i1) wd
    . intro η vb z4;rw[ms,o2,Finsupp.smul_apply,finsetSum_apply,sum_eq_zero,smul_zero];intro j _
      by_cases qt:K.fc η j=Z
      . rcases vg η j qt with rfl | rfl
        . exact (z4 rfl).elim
        . exact absurd hf (mem_support_iff.mp vb)
      . rw[Finsupp.smul_apply,Finsupp.single_eq_of_ne (Ne.symm qt),smul_zero]
    . intro h';exact absurd qo h'
  . have wt:c p=0:=nMs.mp qo;rw[wt,mZ];apply sum_eq_zero;intro η vb;have z4:η≠p:=fun h=>qo (h ▸ vb);rw[ms,o2,Finsupp.smul_apply,finsetSum_apply,sum_eq_zero,smul_zero];intro j _
    by_cases qt:K.fc η j=Z
    . rcases vg η j qt with rfl | rfl
      . exact (z4 rfl).elim
      . exact absurd hf (mem_support_iff.mp vb)
    . rw[Finsupp.smul_apply,Finsupp.single_eq_of_ne (Ne.symm qt),smul_zero]
 rw[vq] at qk;have vp:(-1:Q0)^i1.val≠0:=pow_ne_zero _ (by norm_num);exact (mul_eq_zero.mp qk).resolve_left vp
lemma s3 {l:ℕ}(Q:Fs (Fin (l+1)->ℤ))(a:J)(k:0 < a){b:Fin (l+1)->ℤ}(f:b∈Q)(d:∀z∈Q,z 0<=b 0)(c:(fC Q a k).ch.obj (l+1))(hc:(fC Q a k).ch.d l c=0)(g:(fC Q a k).Sp (l+1))(hs:q0 b (g.1.image (fun i=>((q6 Q).equivFin.symm i).1))) :
  c g=0:=by
 have j:∀ (r:ℕ) (g:(fC Q a k).Sp (l+1)),q0 b (g.1.image (fun i=>((q6 Q).equivFin.symm i).1))->((g.1.image (fun i=>((q6 Q).equivFin.symm i).1)).filter (fun u=>u 0=b 0)).card=r+1->
   c g=0:=by
  intro r
  induction r with
  | zero=>exact fun g hs e=>s1 Q a k f d c hc g hs e
  | succ r o=>exact fun g hs e=>s2 Q a k f c hc r o g hs e
 obtain⟨h,_,_⟩:=r8 Q a k g b hs;have n:0 < ((g.1.image (fun i=>((q6 Q).equivFin.symm i).1)).filter (fun u=>u 0=b 0)).card :=card_pos.mpr ⟨b,mfl.mpr ⟨h,rfl⟩⟩;obtain⟨r,p⟩:=Nat.exists_eq_succ_of_ne_zero n.ne';exact j r g hs p
lemma s4 {d:ℕ}(hd:1<=d)(Q:Fs (Fin d->ℤ))(h:J)(Y:0 < h) :
  SS ((fC Q h Y).ch.H d):=by
 obtain⟨g,rfl⟩:∃g,d=g+1:=Nat.exists_eq_succ_of_ne_zero (by omega)
 suffices hcyc0:∀ (m:ℕ) (Q:Fs (Fin (g+1)->ℤ)),Q.card=m->∀c:(fC Q h Y).ch.obj (g+1),
    (fC Q h Y).ch.d g c=0->c=0 by
  have h0:∀z:(fC Q h Y).ch.cy (g+1),z=0:=fun z =>se (hcyc0 Q.card Q rfl z.val z.property);refine⟨fun x y=>?_⟩;obtain⟨a,rfl⟩:=smq _ x;obtain⟨b,rfl⟩:=smq _ y;rw[h0 a,h0 b]
 intro m
 induction m with
 | zero =>
  intro Q T c _;have u1:Q=∅:=card_eq_zero.mp T
  have r2:IsEmpty ((fC Q h Y).Sp (g+1)):=⟨fun e=>by
   rcases (mfl.mp e.2.1).2 with ⟨z,h2,_⟩;rw[u1] at h2;exact notMem_empty z h2⟩
  have:SS ((fC Q h Y).ch.obj (g+1)):=uniqueOfLeft.instSubsingleton;exact sse c 0
 | succ m ih =>
  intro Q T c hc;let K:=fC Q h Y;let V:=q6 Q;let eV:Fin V.card≃V:=V.equivFin.symm;let f:Fin V.card->(Fin (g+1)->ℤ):=fun i=>(eV i).1;have r1:Q.Nonempty:=card_pos.mp (by omega);obtain⟨f0,U,G⟩:=exists_max_image Q (fun z=>z 0) r1;have L:∀e:K.Sp (g+1),q0 f0 (e.1.image f)->c e=0 :=fun e hs=>s3 Q h Y U G c hc e hs;let Q':=Q.erase f0;have X:Q'.card=m:=(by rw[card_erase_of_mem U,T];omega);let K':=fC Q' h Y
  let S':Fs (Fs (Fin V.card)) :=
   univ.filter fun e=>∃z∈Q',q0 z (e.image f)
  have v:S'⊆K.sx:=fun e o=>(by rcases (mfl.mp o).2 with ⟨z,j,hs⟩;exact mfl.mpr ⟨mu _,z,mem_of_mem_erase j,hs⟩);have n:∀e∈S',∀τ⊆e,τ.Nonempty->τ∈S':=fun e o τ h7 h4=>(by rcases (mfl.mp o).2 with ⟨z,j,hs⟩;exact mfl.mpr ⟨mu _,z,j,h4.image _,fun w hw=>hs.2.1 w (fisi h7 hw),fun p0 h6 i2 h5=>hs.2.2 p0 (fisi h7 h6) i2 (fisi h7 h5)⟩);let Ksub:=K.Sx S' v n
  have R:Ksub.cr=K'.cr:=by
   rw[r4 Q' h Y];apply Set.Subset.antisymm
   . rintro x hx;rcases miU2.mp hx with ⟨e,o,p1⟩;rcases (mfl.mp o).2 with ⟨z,j,hs⟩;exact miU2.mpr ⟨z,j,r3 Y hs p1⟩
   . rintro x hx;rcases miU2.mp hx with ⟨z,j,t0⟩;obtain⟨s,hs,_,u0⟩:=q8 Y t0;have t:∀w∈s,w∈V:=fun w hw=>(by refine mbu.mpr ⟨z,mem_of_mem_erase j,mim.mpr ⟨fun k=>decide (w k=z k+1),mu _,funext fun k=>?_⟩⟩;rcases hs.2.1 w hw k with h1 | h1 <;> simp[h1]);let e:Fs (Fin V.card):=s.attach.image fun w=>eV.symm ⟨w.1,t w.1 w.2⟩
     have r:e.image f=s:=by
      ext w;simp only[e,f,mim,mem_attach,true_and,Subtype.exists];constructor
      . rintro⟨_,⟨u,hu,rfl⟩,rfl⟩;simp[hu]
      . intro hw;exact⟨eV.symm ⟨w,t w hw⟩,⟨w,hw,rfl⟩,by simp⟩
     have Z:e∈S':=mfl.mpr ⟨mu _,z,j,r ▸ hs⟩;refine miU2.mpr ⟨e,Z,?_⟩
     have r0:Ksub.pos '' (e:Set (Fin V.card)) =
       (fun (w:Fin (g+1)->ℤ) k=>h*(w k:J)) '' (s:Set (Fin (g+1)->ℤ)):=by
      ext y;simp only[Set.mem_image,mem_coe,<-r,mim];constructor
      . rintro⟨i,hi,rfl⟩;exact⟨f i,⟨i,hi,rfl⟩,rfl⟩
      . rintro⟨w,⟨i,hi,rfl⟩,rfl⟩;exact⟨i,hi,rfl⟩
     change x∈convexHull J (Ksub.pos '' (e:Set (Fin V.card)));rw[r0];exact u0
  have i1:SS (K'.ch.H (g+1)):=(by have h0:∀z:K'.ch.cy (g+1),z=0:=fun z=>se (ih Q' X z.val z.property);refine⟨fun x y=>?_⟩;obtain⟨a,rfl⟩:=smq _ x;obtain⟨b,rfl⟩:=smq _ y;rw[h0 a,h0 b]);have q:SS ((SC K'.cr).H (g+1)) :=(leB _ (K'.tb (g+1))).symm.toEquiv.subsingleton;have f1:SS ((SC Ksub.cr).H (g+1)):=R ▸ q;have f2:SS (Ksub.ch.H (g+1)) :=(leB _ (Ksub.tb (g+1))).toEquiv.subsingleton
  have W:∀e∈c.support,e.1∈S':=by
   intro e o;rcases (mfl.mp e.2.1).2 with ⟨z,h2,hs⟩
   by_cases hz:z=f0
   . subst hz;exact absurd (L e hs) (mem_support_iff.mp o)
   . exact mfl.mpr ⟨mu _,z,mer.mpr ⟨hz,h2⟩,hs⟩
  let F:Ksub.ch.obj (g+1) :=
   lsum Q0 (fun e:K.Sp (g+1) =>
    if h:e.1∈S' then
     lsr (lI:Q0→ₗ[Q0]Q0) (single (⟨e.1,h,e.2.2⟩:Ksub.Sp (g+1)) (1:Q0))
    else 0) c
  let incl:=K.sI v n
  have l:incl.f (g+1) F=c:=by
   have h3:c=∑e∈c.support,c e•single e 1:=(by ext e;by_cases h1:c e=0 <;> simp[h1,fsa]);dsimp only[F,incl,GS.sI]
   conv_lhs=>rw[h3]
   conv_rhs=>rw[h3]
   rw[mS,mS];apply fsc0;intro e o;simp only[ms,lSg,dif_pos (W e o),sra,lia,os,lmapDomain_apply,mapDomain_single];rfl
  have P:Ksub.ch.d g F=0:=(by have p2:Function.Injective (incl.f g) :=mapDomain_injective (fun _ _ h=>se (ca (fun x:K.Sp g=>x.1) h));apply p2;rw[mz];have c0:=lcf (incl.comm g) F;simp only[lca] at c0;rw[<-c0,l,hc]);have h0:Ksub.ch.kH (g+1) ⟨F,P⟩=0:=sse _ _;rw[QC.kZ] at h0;rcases h0 with ⟨b,hb⟩;dsimp only at hb;have i0:=Ksub.cG (p:=g+2) (by omega);rw[sse b 0,mz] at hb;rw[<-l,<-hb,mz]
lemma s5 {d:ℕ}(hd:1<=d)(V:Set (Fin d->J))(hV:iO V)(i:ℕ)(hi:d<=i) :
  SS ((SC V).H i):=by
 refine⟨fun x y=>?_⟩;obtain⟨G,rfl⟩:=smq _ x;obtain⟨F,rfl⟩:=smq _ y;rw[<-sub_eq_zero,<-mB];change (SC V).kH i (G-F)=0;rw[QC.kZ];let z:=(G-F).val;let Kz:Set (Fin d->J):=⋃c∈z.support,sRg (fun t:Sd i=>(c t).val);have u:Kz⊆V:=(by rintro p hp;rcases miU2.mp hp with ⟨c,_,t,rfl⟩;exact (c t).property);have b:ICp Kz:=(by have:Kz=⋃c:z.support,sRg (fun t:Sd i=>(c.1 t).val):=(by ext p;simp[Kz]);rw[this];refine isCompact_iUnion fun c=>?_;have Y:CompactSpace (Sd i):=(by exact ick.mp (isCompact_stdSimplex J (Fin (i+1))));exact isCompact_range (cc1 c.1.continuous))
 have s:∃ (Q:Fs (Fin d->ℤ)) (h:J) (l:0 < h),
   Kz⊆(fC Q h l).cr/\(fC Q h l).cr⊆V:=by
  by_cases h4:Kz.Nonempty
  ·
   have a:∀p∈Kz,∃r > 0,ball p (2*r)⊆V:=fun p hp=>(by obtain⟨ε,i1,u0⟩:=mOi.mp hV p (u hp);exact⟨ε/2,half_pos i1,by rwa[mul_div_cancel₀ _ two_ne_zero]⟩);obtain⟨t,j⟩:=b.elim_finite_subcover (fun p:Kz=>ball p.1 (cc (a p.1 p.2))) (fun _=>mob) (fun p hp=>miU.mpr ⟨⟨p,hp⟩,mem_ball_self (ccs (a p hp)).1⟩);have v:t.Nonempty:=(by obtain⟨p,hp⟩:=h4;rcases miU2.mp (j hp) with ⟨q,f0,_⟩;exact⟨q,f0⟩);let ρ:J:=t.inf' v (fun q=>cc (a q.1 q.2));have e:0 < ρ:=(lt_inf'_iff v).mpr fun q _=>(ccs (a q.1 q.2)).1
   have n:∀p∈Kz,ball p ρ⊆V:=by
    intro p hp x hx;rcases miU2.mp (j hp) with ⟨q,f0,p2⟩;have h6:ρ<=cc (a q.1 q.2):=inf'_le _ f0
    have p0:dist x q.1 < 2*cc (a q.1 q.2):=by
     calc dist x q.1<=dist x p+dist p q.1:=dist_triangle _ _ _
       _ < ρ+cc (a q.1 q.2):=add_lt_add hx p2
       _<=2*cc (a q.1 q.2):=by linarith
    exact (ccs (a q.1 q.2)).2 p0
   let h:J:=ρ/2;have l:0 < h:=half_pos e;obtain⟨R,hR⟩:=b.isBounded.subset_closedBall (0:Fin d->J);let B:ℤ:=Nat.ceil ((max R 0)/h)+2;let h5:Fs (Fin d->ℤ):=piFinset fun _=>Finset.Icc (-B) B;let Q:Fs (Fin d->ℤ):=h5.filter (fun w=>(gC h w∩Kz).Nonempty);refine⟨Q,h,l,?_,?_⟩
   . rw[r4];intro p hp;let w:Fin d->ℤ:=fun k=>Int.floor (p k/h)
     have T:p∈gC h w:=fun k=>by
      constructor
      . exact (le_div_iff₀' l).mp (Int.floor_le (p k/h))
      . exact ((div_le_iff₀' l).mp (Int.lt_floor_add_one (p k/h)).le)
     have P:w∈h5:=by
      rw[mem_piFinset];intro k;rw[Finset.mem_Icc];have r1:dist p 0<=R:=hR hp;have r0:|p k|<=max R 0:=(by have h1:|p k|<=dist p 0:=(by simpa[Real.dist_eq] using dist_le_pi_dist p 0 k);exact h1.trans (r1.trans (le_max_left R 0)));have X:|p k/h|<=(max R 0)/h:=(by rw[abs_div,abs_of_pos l];exact div_le_div_of_nonneg_right r0 l.le);have h7:(max R 0)/h<=(Nat.ceil ((max R 0)/h):J):=Nat.le_ceil _;have w0:-((Nat.ceil ((max R 0)/h):J)+1)<=(w k:J):=(by have:=(abs_le.mp X).1;have:=Int.lt_floor_add_one (p k/h);linarith);have x9:(w k:J)<=(Nat.ceil ((max R 0)/h):J):=(by have:=(abs_le.mp X).2;have:=Int.floor_le (p k/h);linarith);constructor
      . have:(-B:J)<=(w k:J):=(by dsimp only[B];push_cast;linarith);exact_mod_cast this
      . have:(w k:J)<=(B:J):=(by dsimp only[B];push_cast;linarith);exact_mod_cast this
     exact miU2.mpr ⟨w,mfl.mpr ⟨P,p,T,hp⟩,T⟩
   . rw[r4];rintro x hx;rcases miU2.mp hx with ⟨w,p1,i2⟩;rcases (mfl.mp p1).2 with ⟨p,T,f2⟩;apply n p f2;have Z:dist x p<=h:=(by rw[dist_pi_le_iff l.le];intro k;rw[Real.dist_eq,abs_le];have ⟨lx,ux⟩:=i2 k;have ⟨lp,up⟩:=T k;constructor <;> linarith);exact lt_of_le_of_lt Z (half_lt_self e)
  . refine⟨∅,1,one_pos,?_,?_⟩
    . rw[Set.not_nonempty_iff_eq_empty.mp h4];exact Set.empty_subset _
    . rw[r4];simp
 obtain⟨Q,h,l,c0,h3⟩:=s;let K:=fC Q h l;let L:C(K.cr,V):=⟨fun p=>⟨p.1,h3 p.2⟩,cs1 _⟩
 let zP:(SC K.cr).obj i :=
  lsum Q0 (fun c:C(Sd i,V) =>
   if hs:∀t,(c t).val∈K.cr then
    lsr (lI:Q0→ₗ[Q0]Q0) (single (⟨fun t=>⟨(c t).val,hs t⟩,(cc1 c.continuous).subtype_mk _⟩:C(Sd i,K.cr)) (1:Q0))
   else 0) z
 have f:(SC.m L).f i zP=z:=by
  have W:z=∑c∈z.support,z c•single c 1:=(by ext c;by_cases h:z c=0 <;> simp[h,fsa]);dsimp only[zP]
  conv_lhs=>rw[W]
  conv_rhs=>rw[W]
  rw[mS,mS];apply fsc0;intro c i0;have hs:∀t,(c t).val∈K.cr:=fun t =>c0 (miU2.mpr ⟨c,i0,t,rfl⟩);simp only[ms,lSg,dif_pos hs,sra,lia,os];congr 1;rw[SC.ms0];congr 1
 have f1:SS (K.ch.H i):=by
  rcases eq_or_lt_of_le hi with rfl | r2
  . exact s4 hd Q h l
  . exact K.cs r2
 have U:SS ((SC K.cr).H i) :=(leB _ (K.tb i)).symm.toEquiv.subsingleton
 cases i with
 | zero=>omega
 | succ i' =>
  have o:(SC K.cr).d i' zP=0:=by
   have h2:Function.Injective ((SC.m L).f i') :=mapDomain_injective (fun v0 u1 h=>by
     apply ContinuousMap.ext;intro t;apply se;exact ca (fun y:V=>y.val) (ca (fun g:C(Sd i',V)=>g t) h))
   apply h2;rw[mz];have hc:=lcf ((SC.m L).comm i') zP;simp only[lca] at hc;rw[<-hc,f];exact (G-F).property
  have h0:(SC K.cr).kH (i'+1) ⟨zP,o⟩=0:=sse _ _;rw[QC.kZ] at h0;rcases h0 with ⟨bP,t0⟩;refine⟨(SC.m L).f (i'+2) bP,?_⟩;have hc:=lcf ((SC.m L).comm (i'+1)) bP;simp only[lca] at hc;rw[hc,t0,f]
lemma s6 {d:ℕ}(hd:1<=d)(X:Type)[TS X](Us:Fs (Set X))(s:∀U∈Us,iO U)(w:∀U∈Us,∃ (V:Set (Fin d->J)),iO V/\Ne0 (U≃ₜV))(Q:(⋃U∈Us,U)=Set.univ)(i:ℕ)(hi:d < i) :
  SS ((SC X).H i):=by
 suffices hsub:∀ (S:Fs (Set X)),S⊆Us->
   ∀j,d < j->SS ((SC (⋃U∈S,U:Set X)).H j) by
  have h:=hsub Us (Finset.Subset.refl _) i hi
  let e:(⋃U∈Us,U:Set X)≃ₜX :=
   { toFun:=val
     invFun:=fun x=>⟨x,Q ▸ smu x⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=csv
     continuous_invFun:=cid.subtype_mk _ }
  exact (SC.he e.toHomotopyEquiv i).symm.toEquiv.subsingleton
 intro S
 induction S using induction_on with
 | empty =>intro _ j _;have:IsEmpty (⋃U∈(∅:Fs (Set X)),U:Set X):=⟨fun x=>by have Z:=x.property;simp at Z⟩;exact SC.hm j
 | insert A S hA ih =>
  intro Y j hj;have t:A∈Us:=Y (mem_insert_self A S);have o:S⊆Us:=fun U L=>Y (mem_insert_of_mem L);let W:Set X:=⋃U∈insert A S,U;let WS:Set X:=⋃U∈S,U;let g:Set W:={x|x.val∈A};let f:Set W:={x|x.val∈WS};have r:iO g:=(s A t).preimage csv;have q:iO f:=(by have c:iO WS:=(by have:WS=⋃U:S,U.1:=(by ext x;simp[WS]);rw[this];exact isOpen_iUnion fun U=>s U.1 (o U.2));exact c.preimage csv)
  have y:g∪f=Set.univ:=by
   ext x;simp only[mUn,smu,iff_true,g,f,mOp];have Z:=x.property;simp only[W,mIs,miU,exists_prop] at Z;rcases Z with ⟨U,rfl | L,T⟩
   . left;exact T
   . right;exact miU2.mpr ⟨U,L,T⟩
  obtain⟨VA,l,⟨eA⟩⟩:=w A t
  let F:g≃ₜA :=
   { toFun:=fun x=>⟨x.val.val,x.property⟩
     invFun:=fun a=>⟨⟨a.val,miU2.mpr ⟨A,mem_insert_self A S,a.property⟩⟩,a.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=(cc1 csv).subtype_mk _
     continuous_invFun:=(cs1 _).subtype_mk _ }
  have h1:SS ((SC g).H j):=(by have:=s5 hd VA l j hj.le;exact (SC.he (F.trans eA).toHomotopyEquiv j).toEquiv.subsingleton)
  let z:f≃ₜWS :=
   { toFun:=fun x=>⟨x.val.val,x.property⟩
     invFun:=fun b=>⟨⟨b.val,by
      rcases miU2.mp b.property with ⟨U,L,G⟩;exact miU2.mpr ⟨U,mem_insert_of_mem L,G⟩⟩,b.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=(cc1 csv).subtype_mk _
     continuous_invFun:=csm (csm csv fun b=>by
       rcases miU2.mp b.property with ⟨U,L,G⟩;exact miU2.mpr ⟨U,mem_insert_of_mem L,G⟩)
      (fun b=>b.property) }
  have h2:SS ((SC f).H j):=(by have:=ih o j hj;exact (SC.he z.toHomotopyEquiv j).toEquiv.subsingleton)
  cases j with
  | zero=>omega
  | succ k =>
   have hk:d<=k:=(by omega);have c:iO WS:=(by have:WS=⋃U:S,U.1:=(by ext x;simp[WS]);rw[this];exact isOpen_iUnion fun U=>s U.1 (o U.2));let Vint:Set (Fin d->J):={v|∃hv:v∈VA,(eA.symm ⟨v,hv⟩).val∈WS};have p:iO Vint:=(by have n:iO {v:VA|(eA.symm v).val∈WS} :=c.preimage (cc1 eA.symm.continuous);have P:val '' {v:VA|(eA.symm v).val∈WS}=Vint:=(by ext v;simp[Vint]);rw[<-P];exact l.isOpenMap_subtype_val _ n)
   let R:(g∩f:Set W)≃ₜVint :=
    { toFun:=fun x =>
       ⟨(eA ⟨x.val.val,x.property.1⟩).val,⟨(eA ⟨x.val.val,x.property.1⟩).property,by
         have h1:=eA.symm_apply_apply ⟨x.val.val,x.property.1⟩;rw[h1];exact x.property.2⟩⟩
      invFun:=fun v =>
       let a:=eA.symm ⟨v.val,v.property.1⟩
       ⟨⟨a.val,miU2.mpr ⟨A,mem_insert_self A S,a.property⟩⟩,⟨a.property,v.property.2⟩⟩
      left_inv:=fun x=>by
       apply se;apply se;exact ca (fun a:A=>a.val) (eA.symm_apply_apply ⟨x.val.val,x.property.1⟩)
      right_inv:=fun v=>by
       apply se;exact ca (fun u:VA=>u.val) (eA.apply_symm_apply ⟨v.val,v.property.1⟩)
      continuous_toFun :=(cc1 (eA.continuous.comp ((cc1 csv).subtype_mk _))).subtype_mk _
      continuous_invFun :=((cc1 (eA.symm.continuous.comp (cs1 _))).subtype_mk _).subtype_mk _ }
   have h3:SS ((SC (g∩f:Set W)).H k):=(by have:=s5 hd Vint p k hk;exact (SC.he R.toHomotopyEquiv k).toEquiv.subsingleton);exact m9 r q y h1 h2 h3
lemma s7 {N:ℕ}{Y U:Set (Fin N->J)}(f0:ICp Y)(hf:iO U)(vf:Y⊆U)(r:C(U,Y))(y0:∀y:Y,r ⟨y.1,vf y.2⟩=y)(f:C(Y,Y))(qj:∀y:Y,f y≠y)(z9:Ne0 (Ht0 f (cI Y))) : (∀i,MF Q0 ((SC Y).H i))/\(∀i,N < i->SS ((SC Y).H i))/\
  ∑i∈frg (N+1),(-1:Q0)^i*(finrank Q0 ((SC Y).H i):Q0)=0:=by
 by_cases qv:Y.Nonempty
 ·
  have y6:CompactSpace Y:=ick.mp f0;have qb:Ne0 Y:=qv.to_subtype;have i2:Continuous (fun y:Y=>dist (f y).val y.val) :=(cc1 f.continuous).dist csv;obtain⟨r1,_,t0⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty i2.continuousOn;let δ:J:=dist (f r1).val r1.val;have vh:0 < δ:=dist_pos.mpr (fun h=>qj r1 (se h));have qc:∀y:Y,δ<=dist (f y).val y.val:=fun y=>t0 (smu y);let h4:Set U:={u:U|dist (r u).val u.val < δ/4};have X:iO h4 :=isOpen_lt ((cc1 r.continuous).dist csv) cc0;let h2:Set (Fin N->J):=val '' h4;have p0:iO h2:=hf.isOpenMap_subtype_val _ X;have h6:h2⊆U:=(by rintro _ ⟨u,_,rfl⟩;exact u.2)
  have hd:Y⊆h2:=fun y hy =>
   ⟨⟨y,vf hy⟩,by
    change dist (r ⟨y,vf hy⟩).val y < δ/4;rw[y0 ⟨y,hy⟩,dist_self];linarith,rfl⟩
  have n:∀y∈Y,∃vk > 0,ball y (2*vk)⊆h2:=fun y hy=>(by obtain⟨ε,qn,d⟩:=mOi.mp p0 y (hd hy);exact⟨ε/2,half_pos qn,by rwa[mul_div_cancel₀ _ two_ne_zero]⟩);obtain⟨qp,hl⟩:=f0.elim_finite_subcover (fun y:Y=>ball y.1 (cc (n y.1 y.2))) (fun _=>mob) (fun y hy=>miU.mpr ⟨⟨y,hy⟩,mem_ball_self (ccs (n y hy)).1⟩);have ho:qp.Nonempty:=(by rcases miU2.mp (hl r1.2) with ⟨q,ve,_⟩;exact⟨q,ve⟩);let ρ:J:=qp.inf' ho (fun q=>cc (n q.1 q.2));have p1:0 < ρ:=(lt_inf'_iff ho).mpr fun q _=>(ccs (n q.1 q.2)).1
  have z7:∀y∈Y,ball y ρ⊆h2:=by
   intro y hy x hx;rcases miU2.mp (hl hy) with ⟨q,ve,wl⟩;have xb:=inf'_le (f:=fun q:Y=>cc (n q.1 q.2)) ve
   exact (ccs (n q.1 q.2)).2 (by
    calc dist x q.1<=dist x y+dist y q.1:=dist_triangle _ _ _
      _ < ρ+cc (n q.1 q.2):=add_lt_add hx wl
      _<=2*cc (n q.1 q.2):=by linarith)
  let h:J:=min (ρ/2) (δ/10);have hh:0 < h:=lt_min (half_pos p1) (by positivity);have qz:h < ρ:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self p1);have wh:4*h < 3*δ/4:=(by have:=min_le_right (ρ/2) (δ/10);linarith);obtain⟨R,hR⟩:=f0.isBounded.subset_closedBall (0:Fin N->J);let B:ℤ:=Nat.ceil ((max R 0)/h)+2;let we:Fs (Fin N->ℤ):=piFinset fun _=>Finset.Icc (-B) B;let Q:Fs (Fin N->ℤ):=we.filter (fun w=>(gC h w∩Y).Nonempty);let K:=fC Q h hh
  have wd:Y⊆K.cr:=by
   rw[r4];intro y hy;let w:Fin N->ℤ:=fun k=>Int.floor (y k/h);have qo:y∈gC h w:=fun k =>⟨(le_div_iff₀' hh).mp (Int.floor_le _),(div_le_iff₀' hh).mp (Int.lt_floor_add_one _).le⟩
   have qe:w∈we:=by
    rw[mem_piFinset];intro k;rw[Finset.mem_Icc];have wo:dist y 0<=R:=hR hy;have wm:|y k|<=max R 0:=(by have h1:|y k|<=dist y 0:=(by simpa[Real.dist_eq] using dist_le_pi_dist y 0 k);exact h1.trans (wo.trans (le_max_left R 0)));have qu:|y k/h|<=(max R 0)/h:=(by rw[abs_div,abs_of_pos hh];exact div_le_div_of_nonneg_right wm hh.le);have wi:(max R 0)/h<=(Nat.ceil ((max R 0)/h):J):=Nat.le_ceil _;have wb:-((Nat.ceil ((max R 0)/h):J)+1)<=(w k:J):=(by have:=(abs_le.mp qu).1;have:=Int.lt_floor_add_one (y k/h);linarith);have wc:(w k:J)<=(Nat.ceil ((max R 0)/h):J):=(by have:=(abs_le.mp qu).2;have:=Int.floor_le (y k/h);linarith)
    exact⟨by exact_mod_cast (show (-B:J)<=(w k:J) by dsimp only[B];push_cast;linarith),
       by exact_mod_cast (show (w k:J)<=(B:J) by dsimp only[B];push_cast;linarith)⟩
   exact miU2.mpr ⟨w,mfl.mpr ⟨qe,y,qo,hy⟩,qo⟩
  have y3:K.cr⊆h2:=(by rw[r4];rintro x hx;rcases miU2.mp hx with ⟨w,wt,wr⟩;rcases (mfl.mp wt).2 with ⟨y,qo,wn⟩;apply z7 y wn;have vb:dist x y<=h:=(by rw[dist_pi_le_iff hh.le];intro k;rw[Real.dist_eq,abs_le];have ⟨lx,ux⟩:=wr k;have ⟨ly,uy⟩:=qo k;constructor <;> linarith);exact lt_of_le_of_lt vb qz);have vg:K.cr⊆U:=y3.trans h6
  let Z:C(K.cr,Y) :=
   ⟨fun x=>r ⟨x.1,vg x.2⟩,r.continuous.comp (cs1 _)⟩
  let o:C(Y,K.cr) :=
   ⟨fun y=>⟨y.1,wd y.2⟩,cs1 _⟩
  let g:C(K.cr,K.cr):=o.comp (f.comp Z);have P:Z.comp o=cI Y:=(by apply ContinuousMap.ext;intro y;exact y0 y);have z8:∀x:K.cr,4*h < dist (g x).val x.val:=(by intro x;have qd:x.val∈h2:=y3 x.2;rcases qd with ⟨u,qf,vz⟩;have wu:r ⟨x.val,vg x.2⟩=r u:=ca r (se vz.symm);have xa:dist (Z x).val x.val < δ/4:=(by change dist (r ⟨x.val,vg x.2⟩).val x.val < δ/4;rw[wu,<-vz];exact qf);have xc:δ<=dist (f (Z x)).val (Z x).val:=qc (Z x);have qt:dist (f (Z x)).val (Z x).val<=dist (f (Z x)).val x.val+dist x.val (Z x).val :=dist_triangle _ _ _;rw[dist_comm x.val (Z x).val] at qt;change 4*h < dist (f (Z x)).val x.val;linarith);have i0:∀i,MF Q0 ((SC K.cr).H i):=fun i=>(by have:=K.cf i;exact Module.Finite.equiv (leB _ (K.tb i)));have y2:∀i,MF Q0 ((SC Y).H i):=fun i=>(by have:=i0 i;refine Module.Finite.of_surjective ((SC.m Z).HM i) (fun y=>⟨(SC.m o).HM i y,?_⟩);rw[<-lca,<-QM.hc,<-SC.mc,P,SC.mi,QM.hi,lia]);have qm:∀i,N < i->SS ((SC Y).H i):=fun i hi=>(by have:=K.cs hi;have wg:SS ((SC K.cr).H i) :=(leB _ (K.tb i)).symm.toEquiv.subsingleton;refine⟨fun a b=>?_⟩;have ha:((SC.m Z).HM i) ((SC.m o).HM i a)=a:=(by rw[<-lca,<-QM.hc,<-SC.mc,P,SC.mi,QM.hi,lia]);have hb:((SC.m Z).HM i) ((SC.m o).HM i b)=b:=(by rw[<-lca,<-QM.hc,<-SC.mc,P,SC.mi,QM.hi,lia]);rw[<-ha,<-hb,sse ((SC.m o).HM i a) ((SC.m o).HM i b)])
  have qw:∀i,lTr Q0 ((SC K.cr).H i) ((SC.m g).HM i) =
    (finrank Q0 ((SC Y).H i):Q0):=by
   intro i;have:=i0 i;have:=y2 i;obtain⟨z2⟩:=z9
   have va:(SC.m g).HM i=((SC.m o).HM i).comp ((SC.m Z).HM i):=by
    have qy:Ht0 g (o.comp Z) :=
     { toFun:=fun sx=>o (z2 (sx.1,Z sx.2))
       continuous_toFun:=o.continuous.comp (z2.continuous.comp (cf1.prodMk (Z.continuous.comp cf2)))
       map_zero_left:=fun x=>by change o (z2 (0,Z x))=o (f (Z x));rw[z2.apply_zero]
       map_one_left:=fun x=>by change o (z2 (1,Z x))=o (Z x);rw[z2.apply_one];rfl }
    rw[SC.hH qy i,SC.mc,QM.hc]
   rw[va];let W:=(SC.m o).HM i;let y4:=(SC.m Z).HM i;have wa:y4.comp W=lI:=(by rw[<-QM.hc,<-SC.mc,P,SC.mi,QM.hi]);have vs:Function.Injective W :=Function.LeftInverse.injective (fun y=>lcf wa y);let Wq:=(SC K.cr).H i ⧸ range W;have vi:MF Q0 Wq :=Module.Finite.of_surjective (mkQ _) (smq _)
   have wv:=o6 W (mkQ (range W))
    vs (smq _) (ker_mkQ _).symm
    lI (W.comp y4) 0
    (by rw[comp_assoc,wa,LinearMap.comp_id])
    (by apply lEx;intro x;change mkQ (range W) (W (y4 x))=0;rw[mQa,qmk];exact⟨y4 x,rfl⟩)
   rw[wv,LinearMap.trace_id,mz,az]
  have vj:CompactSpace K.cr:=(by have v0:ICp K.cr:=(by rw[r4];have:(⋃z∈Q,gC h z)=⋃z:Q,gC h z.1:=(by ext x;simp);rw[this];refine isCompact_iUnion fun z=>?_;have ww:gC h z.1=Set.univ.pi (fun k=>Icc (h*(z.1 k:J)) (h*((z.1 k:J)+1))):=(by ext x;simp only[gC,mOp,Set.mem_univ_pi,Set.mem_Icc]);rw[ww];exact isCompact_univ_pi fun k=>isCompact_Icc);exact ick.mp v0);have u1:∀x:K.cr,∃v:Fin K.nV,x∈g⁻¹' K.oS v:=fun x=>(by have:=K.iUnion_openStar ▸ smu (g x);rcases miU.mp this with ⟨v,hv⟩;exact⟨v,hv⟩);obtain⟨ε,qn,vr⟩:=lebesgue_number_lemma_of_metric isCompact_univ (fun v:Fin K.nV=>(K.isOpen_openStar v).preimage g.continuous) (fun x _=>miU.mpr (u1 x));obtain⟨m,w0⟩:=exists_nat_gt (2*h/ε)
  have h7:0 < m:=by
   by_contra h0;have wx:m=0:=by omega
   rw[wx] at w0;simp only[Nat.cast_zero] at w0;have:0 < 2*h/ε:=(by positivity);linarith
  have V:(0:J) < (m:J):=Nat.cast_pos.mpr h7;have qi:h/(m:J) < ε/2:=(by rw[div_lt_div_iff₀ V two_pos];have:=(div_lt_iff₀ qn).mp w0;linarith);let K':=fC (r6 Q m) (h/(m:J)) (div_pos hh V)
  have r0:K'.cr=K.cr:=by
   rw[r4,r4];apply Set.Subset.antisymm
   . rintro x hx;rcases miU2.mp hx with ⟨z',wk,vn⟩;rcases mbu.mp wk with ⟨z,x9,wj⟩;rcases mim.mp wj with ⟨a,_,rfl⟩;refine miU2.mpr ⟨z,x9,fun k=>?_⟩;have ⟨wb,wc⟩:=vn k;have xe:(0:J)<=(a k).val:=Nat.cast_nonneg _;have xd:((a k).val:J)+1<=(m:J):=(by exact_mod_cast (a k).isLt);push_cast at wb wc;constructor
     . have:h*(z k:J)<=(h/(m:J))*((m:J)*(z k:J)+((a k).val:J)):=(by field_simp[V.ne'];nlinarith);linarith
     . have:(h/(m:J))*((m:J)*(z k:J)+((a k).val:J)+1)<=h*((z k:J)+1):=(by field_simp[V.ne'];nlinarith);linarith
   . rintro x hx;rcases miU2.mp hx with ⟨z,x9,wp⟩;have ws:x∈K.cr:=(by rw[r4];exact miU2.mpr ⟨z,x9,wp⟩);rcases miU2.mp ws with ⟨l,qa,qr⟩;have d:=r7 Q h hh m h7 l qa;rw[<-d] at qr;rcases miU2.mp qr with ⟨e,z5,vm⟩;have vo:x∈K'.cr:=miU2.mpr ⟨e,(mfl.mp z5).1,vm⟩;rwa[r4] at vo
  let r2:K'.cr≃ₜK.cr :=
   { toFun:=fun x=>⟨x.1,r0 ▸ x.2⟩
     invFun:=fun x=>⟨x.1,r0.symm ▸ x.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=cs1 _
     continuous_invFun:=cs1 _ }
  let f2:C(K'.cr,K.cr):=⟨r2,r2.continuous⟩;let g':C(K'.cr,K.cr):=g.comp f2;have i1:Ne0 (Fin K.nV):=(by have vv:Q.Nonempty:=(by have hy:=wd r1.2;rw[r4] at hy;rcases miU2.mp hy with ⟨z,x9,_⟩;exact⟨z,x9⟩);obtain⟨z,x9⟩:=vv;have vu:(q6 Q).Nonempty :=⟨z,mbu.mpr ⟨z,x9,mim.mpr ⟨fun _=>false,mu _,by ext k;simp⟩⟩⟩;exact Fin.pos_iff_nonempty.mp (card_pos.mpr vu))
  obtain⟨φ,⟨y8⟩,y7⟩:=p8 K K' g' ε qn (fun x=>by
    obtain⟨v,hv⟩:=vr (r2 x) (smu _);refine⟨v,fun y wq=>hv (show dist y.val x.val < ε from by rw[dist_comm];exact wq)⟩)
   (fun e G x hx y hy=>lt_of_le_of_lt (r5 _ _ _ G hx hy) qi)
   i1
  obtain⟨c,F,h5⟩ :=p5 K K' (r7 Q h hh m h7);obtain⟨j,h3,z3⟩:=φ.exists_chainMap;let T:QM K.ch K.ch:=j.comp c
  have qh:Ne0 (QH (((SC.m f2).comp K'.ts).comp c) K.ts):=by
   apply p6 K _ _ (fun l=>K.gm l) (fun l qa x hx=>miU2.mpr ⟨l,qa,hx⟩) (fun _ _=>convex_convexHull J _) (fun l qa=>by obtain⟨v,hv⟩:=K.nM l qa;exact⟨K.pos v,sch J _ ⟨v,hv,rfl⟩⟩) (fun _ _ _ d _=>convexHull_mono (image_mono (coe_subset.mpr d)))
   . intro p l e G t;let c0:=c.f p (single l 1);have f1:c0=∑L∈c0.support,c0 L•single L 1:=(by ext L;by_cases h1:c0 L=0 <;> simp[h1,fsa]);change e∈((SC.m f2).f p (K'.ts.f p c0)).support at G;rw[f1,mS,mS] at G;rcases mbu.mp (Finsupp.support_finsetSum G) with ⟨L,vd,hk⟩;rw[ms,ms,K'.tS,SC.ms0] at hk;have vq:e=f2.comp (K'.aS L) :=mSg.mp (support_single_subset (support_smul hk));rw[vq];have d:K'.gm L.1⊆K.gm l.1:=F p l L vd;apply d;rw[<-K'.aR L];exact mem_range_self t
   . intro p l e G t;change e∈(K.ts.f p (single l 1)).support at G;rw[K.tS] at G;rw[mSg.mp (support_single_subset G)];change ((K.aS l) t).val∈K.gm l.1;rw[<-K.aR l];exact mem_range_self t
   . intro l
     have z1:∀x:(SC K'.cr).obj 0,
       o9 K.cr ((SC.m f2).f 0 x)=o9 K'.cr x:=fun x=>by
      have f1:x=∑L∈x.support,x L•single L 1:=(by ext L;by_cases h1:x L=0 <;> simp[h1,fsa]);rw[f1,mS,mS,mS];apply fsc0;intro L _;rw[ms,ms,ms,SC.ms0];simp[o9]
     change o9 K.cr ((SC.m f2).f 0 (K'.ts.f 0 (c.f 0 (single l 1)))) =o9 K.cr (K.ts.f 0 (single l 1));rw[z1,<-lca,K'.sA,h5 l,<-lca,K.sA];simp[aug]
  have qg:Ne0 (QH (K.ts.comp j) ((SC.m φ.rl).comp K'.ts)):=by
   apply p6 K' _ _ (fun e=>K.gm (e.image φ.tV)) (fun e G x hx=>miU2.mpr ⟨e.image φ.tV,φ.maps_simp e G,hx⟩) (fun _ _=>convex_convexHull J _) (fun e G=>by
     obtain⟨u,hu⟩:=K'.nM e G;exact⟨K.pos (φ.tV u),sch J _ ⟨φ.tV u,miom _ hu,rfl⟩⟩)
    (fun _ _ _ d _=>convexHull_mono (image_mono (coe_subset.mpr (fisi d))))
   . intro p e s hs t;let c0:=j.f p (single e 1);have f1:c0=∑L∈c0.support,c0 L•single L 1:=(by ext L;by_cases h1:c0 L=0 <;> simp[h1,fsa]);change s∈(K.ts.f p c0).support at hs;rw[f1,mS] at hs;rcases mbu.mp (Finsupp.support_finsetSum hs) with ⟨L,vd,qq⟩;rw[ms,K.tS] at qq;have hr:s=K.aS L :=mSg.mp (support_single_subset (support_smul qq));rw[hr];have d:L.1⊆e.1.image φ.tV:=h3 p e L vd;apply convexHull_mono (image_mono (coe_subset.mpr d));change ((K.aS L) t).val∈K.gm L.1;rw[<-K.aR L];exact mem_range_self t
   . intro p e s hs t;change s∈((SC.m φ.rl).f p (K'.ts.f p (single e 1))).support at hs;rw[K'.tS,SC.ms0] at hs;have hr:s=φ.rl.comp (K'.aS e) :=mSg.mp (support_single_subset hs);rw[hr];exact φ.realize_mem_geom e.2.1 (K'.aS e t) (by rw[<-K'.aR e];exact mem_range_self t)
   . intro e;change o9 K.cr (K.ts.f 0 (j.f 0 (single e 1))) =o9 K.cr ((SC.m φ.rl).f 0 (K'.ts.f 0 (single e 1)));rw[<-lca,K.sA,z3 e,K'.tS,SC.ms0];simp[o9]
  have hg:∀i,
    lTr Q0 (K.ch.H i) (T.HM i)=(finrank Q0 ((SC Y).H i):Q0):=by
   intro i;have:=K.cf i;have:=i0 i;let eK:K.ch.H i≃ₗ[Q0](SC K.cr).H i:=leB _ (K.tb i)
   have ql:(K.ts.HM i).comp (T.HM i)=((SC.m g).HM i).comp (K.ts.HM i):=by
    obtain⟨H1⟩:=qh;obtain⟨H2⟩:=qg;have vy:=H1.hE i;have vx:=H2.hE i;have vw:=SC.hH y8 i
    calc (K.ts.HM i).comp (T.HM i)
        = ((K.ts.comp j).HM i).comp (c.HM i):=by rw[QM.hc,QM.hc,comp_assoc]
      _=(((SC.m φ.rl).comp K'.ts).HM i).comp (c.HM i):=by rw[vx]
      _=((SC.m φ.rl).HM i).comp ((K'.ts.HM i).comp (c.HM i)):=by rw[QM.hc,comp_assoc]
      _=((SC.m g').HM i).comp ((K'.ts.HM i).comp (c.HM i)):=by rw[vw]
      _=((SC.m g).HM i).comp ((((SC.m f2).comp K'.ts).comp c).HM i):=by dsimp only[g'];rw[SC.mc,QM.hc,QM.hc,QM.hc,comp_assoc,comp_assoc]
      _=((SC.m g).HM i).comp (K.ts.HM i):=by rw[vy]
   have vc:(SC.m g).HM i=eK.conj (T.HM i):=(by apply lEx;intro x;obtain⟨y,rfl⟩:=eK.surjective x;simp only[conj_apply,lca,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply];exact (lcf ql y).symm);rw[<-qw i,vc,LinearMap.trace_conj']
  have qk:∀p (l:K.Sp p),(T.f p (single l 1)) l=0:=by
   intro p l
   by_contra hne0
   have hw:l∈(T.f p (single l 1)).support:=mem_support_iff.mpr hne0;let c0:=c.f p (single l 1);have f1:c0=∑e∈c0.support,c0 e•single e 1:=(by ext e;by_cases h:c0 e=0 <;> simp[h,fsa]);change l∈(j.f p c0).support at hw;rw[f1,mS] at hw;rcases mbu.mp (Finsupp.support_finsetSum hw) with ⟨e,G,hj⟩;rw[ms] at hj;have z6:l.1⊆e.1.image φ.tV:=h3 p e l (support_smul hj);have z4:K'.gm e.1⊆K.gm l.1:=F p l e G;obtain⟨v,qs⟩:=K.nM l.1 l.2.1;rcases mim.mp (z6 qs) with ⟨u,y5,vl⟩;let xu:K'.cr:=⟨K'.pos u,miU2.mpr ⟨e.1,e.2.1,sch J _ ⟨u,y5,rfl⟩⟩⟩;have u0:xu.val∈K.gm l.1:=z4 (sch J _ ⟨u,y5,rfl⟩);have y9:K.pos v∈K.gm l.1:=sch J _ ⟨v,qs,rfl⟩;have wz:dist xu.val (K.pos v)<=h:=r5 Q h hh l.2.1 u0 y9;have z0:g' xu∈K.oS v:=vl ▸ y7 e.1 e.2.1 u y5 xu (sch J _ ⟨u,y5,rfl⟩);obtain⟨L,p2,y1,_⟩:=K.eM (g' xu);have vp:v∈L:=(K.mW v (g' xu)).mp z0 L p2 y1;have wy:dist (g' xu).val (K.pos v)<=h :=r5 Q h hh p2 y1 (sch J _ ⟨v,vp,rfl⟩)
   have qt:dist (g (r2 xu)).val (r2 xu).val<=2*h:=by
    calc dist (g (r2 xu)).val (r2 xu).val
        ≤ dist (g' xu).val (K.pos v)+dist (K.pos v) xu.val:=dist_triangle _ _ _
      _=dist (g' xu).val (K.pos v)+dist xu.val (K.pos v):=by rw[dist_comm (K.pos v) xu.val]
      _<=h+h:=add_le_add wy wz
      _=2*h:=by ring
   linarith [z8 (r2 xu)]
  have hq:=o7 K.ch N (fun i=>Module.Finite.of_basis basisSingleOne) (fun i hi=>K.cG hi) T;have qx:∑i∈frg (N+1),(-1:Q0)^i*lTr Q0 (K.ch.obj i) (T.f i)=0:=(by apply sum_eq_zero;intro i _;rw[o8 (T.f i) (qk i),mZ]);rw[qx] at hq;refine⟨y2,qm,?_⟩;rw[fsc rfl (fun i _=>by rw[<-hg i]),<-hq]
 ·
  have wf:IsEmpty Y:=⟨fun y=>qv ⟨y.1,y.2⟩⟩;have d:∀i,SS ((SC Y).H i):=fun i=>SC.hm i;refine⟨fun i=>by have:=d i;infer_instance,fun i _=>d i,?_⟩;apply sum_eq_zero;intro i _;have:=d i;rw[fZs,Nat.cast_zero,mZ]
lemma s8 {d:ℕ}(r:1<=d)(X:Type)[TS X][CompactSpace X][ChartedSpace (O d) X](i:ℕ)(hi:d < i) :
  SS ((SC X).H i):=by
 have c:(Set.univ:Set X)⊆⋃p:X,(chartAt (O d) p).source :=fun p _=>miU.mpr ⟨p,mcs (O d) p⟩;obtain⟨t,f⟩:=isCompact_univ.elim_finite_subcover (fun p:X=>(chartAt (O d) p).source) (fun p=>(chartAt (O d) p).open_source) c;let Us:Fs (Set X):=t.image (fun p=>(chartAt (O d) p).source);have h:∀U∈Us,iO U:=fun U q=>(by rcases mim.mp q with ⟨p,_,rfl⟩;exact (chartAt (O d) p).open_source);have j:(⋃U∈Us,U)=Set.univ:=(by apply Set.eq_univ_of_forall;intro x;rcases miU2.mp (f (smu x)) with ⟨p,n,l⟩;exact miU2.mpr ⟨(chartAt (O d) p).source,miom _ n,l⟩)
 have g:∀U∈Us,∃V:Set (Fin d->J),iO V/\Ne0 (U≃ₜV):=by
  intro U q;rcases mim.mp q with ⟨p,_,rfl⟩;let b:=chartAt (O d) p;let eE:O d≃ₜ(Fin d->J):=(eE (Fin d) J).toHomeomorph;let V:Set (Fin d->J):=eE '' b.target;have e:iO V:=eE.isOpenMap _ b.open_target;have a:∀y:V,eE.symm y.1∈b.target:=fun y=>(by rcases y.2 with ⟨z,hz,k⟩;rw[<-k,eE.symm_apply_apply];exact hz)
  let o:b.source≃ₜV :=
   { toFun:=fun x=>⟨eE (b x.1),⟨b x.1,b.map_source x.2,rfl⟩⟩
     invFun:=fun y=>⟨b.symm (eE.symm y.1),b.map_target (a y)⟩
     left_inv:=fun x=>se (by simp[eE,b.left_inv x.2])
     right_inv:=fun y=>se (by change eE (b (b.symm (eE.symm y.1)))=y.1;rw[b.right_inv (a y),eE.apply_symm_apply])
     continuous_toFun:=(eE.continuous.comp b.continuousOn.domRestrict).subtype_mk _
     continuous_invFun:=(b.continuousOn_symm.comp_continuous (eE.symm.continuous.comp csv) (fun y=>a y)).subtype_mk _ }
  exact⟨V,e,⟨o⟩⟩
 exact s6 r X Us h g j i hi
lemma s9 {n:ℕ}(a:O n≃ᵃ[J]O n) :
  (a:O n->O n)=fun y=>a.linear.toContinuousLinearMap y+a 0:=by
 funext y;have h:=a.map_vadd 0 y;rw[vadd_eq_add,az,vadd_eq_add] at h;exact h
lemma t1 {n:ℕ}(a:O n≃ᵃ[J]O n) :
  ContDiff J ∞ (a:O n->O n):=by
 rw[s9 a];exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const
lemma t2 {n:ℕ}(a:O n≃ᵃ[J]O n)(x:O n) :
  HasFDerivAt (a:O n->O n) a.linear.toContinuousLinearMap x:=by
 rw[s9 a];exact (a.linear.toContinuousLinearMap.hasFDerivAt (x:=x)).add_const (a 0)
section AffineGeometry
variable {n:ℕ} {M:Type} [TS M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M]
 (S:AffineSubspace J (O n))
lemma t3 (b:0 < finrank J S.direction) :
  (S:Set (O n)).Nonempty:=by
 by_contra h
 rw[Set.not_nonempty_iff_eq_empty] at h;have a:S=⊥:=SetLike.coe_injective h;rw[a,AffineSubspace.direction_bot,finrank_bot] at b;omega
lemma t4 (c:InvAff n M S){p q:M}(hp:p∈(chM n q).source) :
  chM n q p∈S<->chM n p p∈S:=by
 let e:=(chM n p).symm.trans (chM n q);have o:chM n p p∈e.source:=(by refine⟨(chM n p).map_source (mcs (O n) p),?_⟩;change cMs n p (chM n p p)∈(chM n q).source;rw[(chM n p).left_inv (mcs (O n) p)];exact hp);obtain⟨U,_,h,_,a,k,d⟩:=c p q (chM n p p) o;have i:chM n q p=a (chM n p p):=(by have l:=k h;dsimp only[e,trans_apply] at l;rw[(chM n p).left_inv (mcs (O n) p)] at l;exact l);rw[i];constructor
 . intro r;have b:a (chM n p p)∈a '' (S:Set (O n)):=(by rw[d];exact r);rcases b with ⟨y,g,f⟩;exact a.injective f ▸ g
 . intro j;have b:a (chM n p p)∈(S:Set (O n)):=(by rw[<-d];exact Set.mem_image_of_mem a j);exact b
lemma t5 (d:InvAff n M S) :
  IsClosed {p:M|chM n p p∈S}:=by
 rw[<-isOpen_compl_iff,isOpen_iff_forall_mem_open];intro q f;have a:IsClosed (S:Set (O n)):=S.closed_of_finiteDimensional;let U:Set M:=(chM n q).source∩(chM n q)⁻¹' (S:Set (O n))ᶜ;refine⟨U,?_,?_,?_⟩
 . intro p ⟨c,b⟩ e;exact b ((t4 S d c).mpr e)
 . exact (chM n q).continuousOn.isOpen_inter_preimage (chM n q).open_source a.isOpen_compl
 . exact⟨mcs (O n) q,f⟩
lemma t6 {x0:O n}(hx1:x0∈S){a:O n≃ᵃ[J]O n}(g:a '' (S:Set (O n))=S) : (∀v∈S.direction,a.linear v∈S.direction)/\(∀v:O n,a.linear v∈S.direction->v∈S.direction)/\
  a x0-x0∈S.direction:=by
 have b:a x0∈S:=(by show a x0∈(S:Set (O n));rw[<-g];exact Set.mem_image_of_mem a hx1);have j:a x0-x0∈S.direction:=vMd b hx1;have f:∀v:O n,a (v+x0)=a.linear v+a x0:=fun v=>(by have:=a.map_vadd x0 v;simpa[vadd_eq_add] using this);refine⟨fun v l=>?_,fun v l=>?_,j⟩
 . have e:v+x0∈S:=(by have:=vAm l hx1;simpa[vadd_eq_add] using this);have c:a (v+x0)∈S:=(by show a (v+x0)∈(S:Set (O n));rw[<-g];exact Set.mem_image_of_mem a e);have d:a (v+x0)-a x0∈S.direction:=vMd c b;have k:a (v+x0)-a x0=a.linear v:=(by rw[f v];abel);exact k ▸ d
 . have c:a (v+x0)∈S:=(by have p:a.linear v +ᵥ a x0∈S:=vAm l b;rw[f v];simpa[vadd_eq_add] using p);have e:a (v+x0)∈a '' (S:Set (O n)):=(by rw[g];exact c);rcases e with ⟨y,h,o⟩;have i:v+x0∈S:=a.injective o ▸ h;have d:(v+x0)-x0∈S.direction:=vMd i hx1;simpa using d
lemma t7 (hk:0 < finrank J S.direction)(F:InvAff n M S) :
  let k:=finrank J S.direction;let Z:={p:M // chM n p p∈S};let N:=fun c:CCp Z=>{z:Z // cMk z=c}
  ∃ (_:Fintype (CCp Z)) (h0:∀c,ChartedSpace (O k) (N c)),(∀c,CompactSpace (N c)/\ConnectedSpace (N c)/\
    @AffineTransitions k (N c) _ (h0 c)):=by
 intro k Z N;obtain⟨x0,hx1⟩:=t3 S hk;have y5:IsClosed {p:M|chM n p p∈S}:=t5 S F
 haveI qi:CompactSpace Z:=ick.mp y5.isCompact
 have qp:finrank J (O k)=finrank J S.direction:=(by simp[O,k]);let d:O k ≃ₗ[J] S.direction:=ofFinrankEq _ _ qp;let l:O k≃L[J]S.direction:=d.toContinuousLinearEquiv;let G:O k->O n:=fun v=>(l v:O n)+x0;let b:O n->O k:=fun y=>l.symm (S.direction.orthogonalProjection (y-x0));have j:Continuous G:=(cc1 l.continuous).add cc0;have X:Continuous b :=l.symm.continuous.comp ((S.direction.orthogonalProjection).continuous.comp (cid.sub cc0));have i:∀v:O k,G v∈S:=fun v=>(by have:=vAm (l v).property hx1;simpa[G,vadd_eq_add] using this);have i1:∀v:O k,b (G v)=v:=fun v=>(by dsimp only[b,G];have qd:((l v:O n)+x0)-x0=(l v:O n):=(by abel);rw[qd,oPs (l v),l.symm_apply_apply]);have s:∀y:O n,y∈S->G (b y)=y:=fun y hy=>(by dsimp only[G,b];have hh:y-x0∈S.direction:=vMd hy hx1;have u1:S.direction.orthogonalProjection (y-x0)=⟨y-x0,hh⟩ :=oPs ⟨y-x0,hh⟩;rw[u1,l.apply_symm_apply];simp)
 have hg:LocallyConnectedSpace Z:=by
  rw[locallyConnectedSpace_iff_subsets_isOpen_isConnected];intro z U0 qr;obtain⟨U,hd,hU,qk⟩:=mem_nhds_iff.mp qr;let e:=chM n z.val;let P:O k:=b (e z.val)
  let W:Set (O k) :=
   {v:O k|∃f2:G v∈e.target,
    (⟨e.symm (G v),(t4 S F (e.map_target f2)).mp (by rw[e.right_inv f2];exact i v)⟩:Z)∈U}
  have h5:iO W:=(by let h6:Set (O k):=G⁻¹' e.target;have Q:iO h6:=e.open_target.preimage j;let g:h6->Z:=fun v =>⟨e.symm (G v.1),(t4 S F (e.map_target v.2)).mp (by rw[e.right_inv v.2];exact i v.1)⟩;have h4:Continuous g :=(e.continuousOn_symm.comp_continuous (j.comp csv) (fun v=>v.2)).subtype_mk _;have p2:val '' (g⁻¹' U)=W:=(by ext v;simp[W,h6,g]);rw[<-p2];exact Q.isOpenMap_subtype_val _ (hU.preimage h4))
  have y9:P∈W:=by
   have r2:G P=e z.val:=s (e z.val) z.property;have ht:G P∈e.target:=r2 ▸ e.map_source (mcs (O n) z.val);refine⟨ht,?_⟩
   have p2:(⟨e.symm (G P),(t4 S F (e.map_target ht)).mp
     (by rw[e.right_inv ht];exact i P)⟩:Z)=z:=by
    apply se;dsimp;rw[r2,e.left_inv (mcs (O n) z.val)]
   rw[p2];exact qk
  obtain⟨r,y0,R⟩:=mOi.mp h5 P y9;let V:Set Z:={w:Z|w.val∈e.source/\b (e w.val)∈ball P r};have z1:iO V:=(by let z4:Set Z:=val⁻¹' e.source;have r1:iO z4:=e.open_source.preimage csv;let h:z4->O k:=fun w=>b (e w.1.1);have z0:Continuous h :=X.comp (e.continuousOn.comp_continuous (cc1 csv) (fun w=>w.2));have qe:val '' (h⁻¹' ball P r)=V:=(by ext w;simp only[V,z4,h,Set.mem_image,Set.mem_preimage,mmb,mOp,Subtype.exists,exists_and_right,exists_eq_right];exact exists_prop);rw[<-qe];exact r1.isOpenMap_subtype_val _ (isOpen_ball.preimage z0));have qj:z∈V:=⟨mcs (O n) z.val,mem_ball_self y0⟩
  have y6:V⊆U:=by
   intro w ⟨Y,h3⟩;obtain⟨f2,ho⟩:=R h3;have qa:G (b (e w.val))=e w.val :=s (e w.val) ((t4 S F Y).mpr w.property)
   have p2:(⟨e.symm (G (b (e w.val))),(t4 S F (e.map_target f2)).mp
     (by rw[e.right_inv f2];exact i _)⟩:Z)=w:=by
    apply se;dsimp;rw[qa,e.left_inv Y]
   exact p2 ▸ ho
  have z2:IsConnected V:=by
   let w0:ball P r->Z:=fun v =>⟨e.symm (G v.1),(t4 S F (e.map_target (R v.2).1)).mp (by rw[e.right_inv (R v.2).1];exact i v.1)⟩;have p1:Continuous w0 :=(e.continuousOn_symm.comp_continuous (j.comp csv) (fun v=>(R v.2).1)).subtype_mk _
   have h7:sRg w0=V:=by
    ext w;constructor
    . rintro⟨⟨v,hv⟩,rfl⟩;refine⟨e.map_target (R hv).1,?_⟩;rw[e.right_inv (R hv).1,i1 v];exact hv
    . rintro⟨Y,h3⟩;refine⟨⟨b (e w.val),h3⟩,se ?_⟩;dsimp only[w0];rw[s (e w.val) ((t4 S F Y).mpr w.property),e.left_inv Y]
   rw[<-h7];have r0:IsConnected (ball P r) :=(convex_ball P r).isConnected (Metric.nonempty_ball.mpr y0)
   haveI:ConnectedSpace (ball P r):=isConnected_iff_connectedSpace.mp r0
   exact isConnected_range p1
  exact⟨V,y6.trans hd,z1,qj,z2⟩
 have c0:∀T:Z,{z:Z|cMk z=cMk T}=connectedComponent T :=
  fun T=>by ext z;exact ConnectedComponents.coe_eq_coe'
 have f1:∀c:CCp Z,iO {z:Z|cMk z=c}:=fun c=>(by obtain⟨T,rfl⟩:=ConnectedComponents.surjective_coe c;rw[c0 T];exact isOpen_connectedComponent);have i0:∀c:CCp Z,IsClosed {z:Z|cMk z=c}:=fun c=>(by obtain⟨T,rfl⟩:=ConnectedComponents.surjective_coe c;rw[c0 T];exact isClosed_connectedComponent)
 have hj:Finite (CCp Z):=by
  obtain⟨t,z8⟩:=isCompact_univ.elim_finite_subcover (fun c:CCp Z=>{z:Z|cMk z=c})
   f1
   (fun z _=>miU.mpr ⟨cMk z,rfl⟩)
  have z9:∀c:CCp Z,c∈t:=fun c=>by
   obtain⟨z,rfl⟩:=ConnectedComponents.surjective_coe c;rcases miU2.mp (z8 (smu z)) with ⟨c',qf,qb⟩
   convert qf;exact qb
  exact @Finite.of_fintype _ ⟨t,z9⟩
 letI y7:Fintype (CCp Z):=Fintype.ofFinite _
 let f:∀ (c:CCp Z) (p:N c),OPH (N c) (O k) :=
  fun c p =>
   let e:=chM n p.val.val;let src:Set (N c):={q:N c|q.val.val∈e.source}
   let tgt:Set (O k) :=
    {v:O k|∃f2:G v∈e.target,
     cMk (⟨e.symm (G v),(t4 S F (e.map_target f2)).mp (by rw[e.right_inv f2];exact i v)⟩:Z)=c}
   have u0:iO src:=e.open_source.preimage (cc1 csv);have t0:iO tgt:=(by let h6:Set (O k):=G⁻¹' e.target;have Q:iO h6:=e.open_target.preimage j;let g:h6->Z:=fun v =>⟨e.symm (G v.1),(t4 S F (e.map_target v.2)).mp (by rw[e.right_inv v.2];exact i v.1)⟩;have h4:Continuous g :=(e.continuousOn_symm.comp_continuous (j.comp csv) (fun v=>v.2)).subtype_mk _;have p2:val '' (g⁻¹' {z:Z|cMk z=c})=tgt:=(by ext v;simp[tgt,h6,g]);rw[<-p2];exact Q.isOpenMap_subtype_val _ ((f1 c).preimage h4))
   have i2:∀q:N c,q∈src->b (e q.val.val)∈tgt:=fun q hq=>by
    have y1:G (b (e q.val.val))=e q.val.val :=s (e q.val.val) ((t4 S F hq).mpr q.val.property);have ht:G (b (e q.val.val))∈e.target:=(by rw[y1];exact e.map_source hq);refine⟨ht,?_⟩
    have p2:(⟨e.symm (G (b (e q.val.val))),(t4 S F (e.map_target ht)).mp
      (by rw[e.right_inv ht];exact i _)⟩:Z)=q.val:=by
     apply se;dsimp;rw[y1,e.left_inv hq]
    rw[p2];exact q.property
   { toFun:=fun q=>b (e q.val.val)
     invFun:=fun v =>
      if hv:v∈tgt then ⟨⟨e.symm (G v),(t4 S F (e.map_target hv.1)).mp (by rw[e.right_inv hv.1];exact i v)⟩,hv.2⟩
      else p
     source:=src
     target:=tgt
     map_source':=i2
     map_target':=fun v hv=>by simp only[dif_pos hv];exact e.map_target hv.1
     left_inv':=fun q hq=>by
      have hv:b (e q.val.val)∈tgt:=i2 q hq;have y1:G (b (e q.val.val))=e q.val.val :=s (e q.val.val) ((t4 S F hq).mpr q.val.property);simp only[dif_pos hv];apply se;apply se;dsimp;rw[y1,e.left_inv hq]
     right_inv':=fun v hv=>by
      simp only[dif_pos hv];rw[e.right_inv hv.1,i1 v]
     open_source:=u0
     open_target:=t0
     continuousOn_toFun :=X.comp_continuousOn (e.continuousOn.comp (cc1 csv).continuousOn (fun q hq=>hq))
     continuousOn_invFun:=by
      have h1:ContinuousOn (fun v:O k=>e.symm (G v)) tgt :=e.continuousOn_symm.comp j.continuousOn (fun v hv=>hv.1);rw[continuousOn_iff_continuous_domRestrict];refine csm (csm ?_ _) _;have ha:Continuous (fun v:tgt=>e.symm (G v.1)) :=continuousOn_iff_continuous_domRestrict.mp h1;refine ha.congr fun v=>?_;change e.symm (G v.1)=((if hv:v.1∈tgt then _ else p):N c).val.val;rw[dif_pos v.2] }
 let h0:∀c:CCp Z,ChartedSpace (O k) (N c):=fun c =>
  { atlas:=sRg (f c)
    chartAt:=f c
    mem_chart_source:=fun p=>mcs (O n) p.val.val
    chart_mem_atlas:=fun p=>mem_range_self p }
 refine⟨y7,h0,fun c=>⟨?_,?_,?_⟩⟩
 . exact ick.mp (i0 c).isCompact
 . obtain⟨T,rfl⟩:=ConnectedComponents.surjective_coe c;have hr:IsConnected {z:Z|cMk z=cMk T}:=(by rw[c0 T];exact isConnected_connectedComponent);exact isConnected_iff_connectedSpace.mp hr
 . intro p q;dsimp;intro x hx
   letI:=h0 c
   let hf:=(f c p).symm.trans (f c q);let z6:=chM n p.val.val;let z5:=chM n q.val.val;let qs:=z6.symm.trans z5;have x9:x∈(f c p).target:=hx.1;have y8:(f c p).symm x∈(f c q).source:=hx.2;have y2:G x∈qs.source:=(by refine⟨x9.1,?_⟩;change z6.symm (G x)∈z5.source;have qc:((f c p).symm x).val.val=z6.symm (G x):=(by change (if hv:x∈_ then _ else p).val.val=_;rw[dif_pos x9]);exact qc ▸ y8);obtain⟨U,z3,hl,_,a,hw,qq⟩:=F p.val.val q.val.val (G x) y2;let W:Set (O k):=(G⁻¹' U)∩hf.source;have h5:iO W:=(z3.preimage j).inter hf.open_source;have ql:x∈W:=⟨hl,hx⟩;obtain⟨o,y4,_⟩:=t6 S hx1 qq
   let f0:O k ≃ₗ[J] O k :=
    leB
     { toFun:=fun v=>d.symm ⟨a.linear (d v:O n),o _ (d v).2⟩
       map_add':=fun u v=>by apply d.injective;apply se;simp
       map_smul':=fun r v=>by apply d.injective;apply se;simp }
     ⟨fun u v qo=>by
      have h1:(d (d.symm ⟨a.linear (d u:O n),o _ (d u).2⟩):O n) =(d (d.symm ⟨a.linear (d v:O n),o _ (d v).2⟩):O n) :=ca (fun w=>(d w:O n)) qo;simp only[apply_symm_apply] at h1
      exact d.injective (se (a.linear.injective h1)),
      fun w=>by
       let v0:O n:=a.linear.symm (d w:O n);have qn:v0∈S.direction:=y4 v0 (by simp[v0]);refine⟨d.symm ⟨v0,qn⟩,?_⟩;apply d.injective;apply se;simp[v0]⟩
   let qh:O k≃ᵃ[J]O k :=
    { toFun:=fun v=>f0 v+b (a x0)
      invFun:=fun w=>f0.symm (w-b (a x0))
      left_inv:=fun v=>by simp
      right_inv:=fun w=>by simp
      linear:=f0
      map_vadd':=fun p0 v=>by
       change f0 (v+p0)+b (a x0)=f0 v+(f0 p0+b (a x0));rw[ma,add_assoc] }
   refine⟨W,h5,ql,Set.inter_subset_right,qh,fun v hv=>?_⟩;have qm:G v∈U:=hv.1;have z7:v∈(f c p).target:=hv.2.1;have h1:hf v=b (z5 (z6.symm (G v))):=(by change b (z5 ((if h:v∈_ then _ else p).val.val))=_;rw[dif_pos z7]);have h2:z5 (z6.symm (G v))=a (G v):=hw qm;change hf v=qh v;rw[h1,h2];have hb:a (G v)-x0=a.linear (d v:O n)+(a x0-x0):=(by have qg:=a.map_vadd x0 (d v:O n);change a ((l v:O n)+x0)-x0=_;have he:(l v:O n)=(d v:O n):=rfl;rw[he];rw[vadd_eq_add,vadd_eq_add] at qg;rw[qg];abel);have u1:S.direction.orthogonalProjection (a.linear (d v:O n)) =⟨a.linear (d v:O n),o _ (d v).2⟩ :=oPs ⟨_,o _ (d v).2⟩
   have y3:b (a (G v)) =
     l.symm ⟨a.linear (d v:O n),o _ (d v).2⟩+b (a x0):=by
    dsimp only[b];rw[hb,ma,ma,u1]
   rw[y3];rfl
end AffineGeometry
lemma t8 {n:ℕ} {M:Type} [TS M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] (cs:ChartedSpace (O n) M) (G:∀p q:M,let e:=(cs.chartAt p).symm.trans (cs.chartAt q)
   ∀x∈e.source,∃U:Set (O n),iO U/\x∈U/\U⊆e.source/\∃a:O n≃ᵃ[J]O n,Set.EqOn e a U) :
  ∃ (N:ℕ) (y:M->(Fin N->J)) (m:ℕ) (s:Fin m->M) (w:Fin m->M->J),Topology.IsClosedEmbedding y/\(∀q:M,CDO J ∞ (y∘(cs.chartAt q).symm) (cs.chartAt q).target)/\(∀p:M,Function.Injective (fderiv J (y∘(cs.chartAt p).symm) (cs.chartAt p p)))/\(∀j p,0<=w j p)/\(∀p,∑j:Fin m,w j p=1)/\(∀j,tsupport (w j)⊆(cs.chartAt (s j)).source)/\
   (∀q:M,∀j:Fin m,CDO J ∞ (w j∘(cs.chartAt q).symm) (cs.chartAt q).target):=by
 letI Y:ChartedSpace (O n) M :=
  { atlas:=sRg cs.chartAt
    chartAt:=cs.chartAt
    mem_chart_source:=cs.mem_chart_source
    chart_mem_atlas:=mem_range_self }
 have f2:HasGroupoid M (contDiffGroupoid ∞ (𝓡 n)):=by
  refine⟨fun {h2 h0} T R=>?_⟩;rcases T with ⟨p,rfl⟩;rcases R with ⟨q,rfl⟩;constructor
  . intro x hx;obtain⟨U,g,V,_,a,W⟩:=G p q x hx.1;exact ((t1 a).contDiffAt.congr_of_eventuallyEq (eEm (g.mem_nhds V) W)).contDiffWithinAt
  . intro x hx;obtain⟨U,g,V,_,a,W⟩:=G q p x hx.1;exact ((t1 a).contDiffAt.congr_of_eventuallyEq (eEm (g.mem_nhds V) W)).contDiffWithinAt
 have f1:IsManifold (𝓡 n) ∞ M:=⟨⟩;obtain⟨N,c,b,r,o⟩ :=exists_embedding_euclidean_of_compact (I:=𝓡 n) (M:=M);let f:EuclideanSpace J (Fin N)≃L[J](Fin N->J):=eE (Fin N) J;let y:M->(Fin N->J):=fun p=>f (c p);have u:Topology.IsClosedEmbedding y:=f.toHomeomorph.isClosedEmbedding.comp r;have h:ContMDiff (𝓡 n) 𝓘(J,Fin N->J) ∞ y :=f.contDiff.contMDiff.comp b;have l:∀q:M,CDO J ∞ (y∘(cs.chartAt q).symm) (cs.chartAt q).target:=fun q=>(by have d:=h.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓡 n) (x:=q));rwa[contMDiffOn_iff_contDiffOn] at d)
 have k:∀p:M,Function.Injective (fderiv J (y∘(cs.chartAt p).symm) (cs.chartAt p p)):=fun p=>by
  have i:DA J (c∘(cs.chartAt p).symm) (cs.chartAt p p):=(by have d:=b.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓡 n) (x:=p));rw[contMDiffOn_iff_contDiffOn] at d;exact (d.contDiffAt ((cs.chartAt p).open_target.mem_nhds ((cs.chartAt p).map_source (cs.mem_chart_source p)))).differentiableAt (by simp));have X:HasMFDerivAt (𝓡 n) (𝓡 N) c p (fderiv J (c∘(cs.chartAt p).symm) (cs.chartAt p p)) :=⟨b.continuous.continuousAt,i.hasFDerivAt.hasFDerivWithinAt⟩;have f0:fderiv J (c∘(cs.chartAt p).symm) (cs.chartAt p p)=mfderiv (𝓡 n) (𝓡 N) c p :=X.mfderiv.symm
  have F:fderiv J (y∘(cs.chartAt p).symm) (cs.chartAt p p) =
    f.toContinuousLinearMap.comp (fderiv J (c∘(cs.chartAt p).symm) (cs.chartAt p p)):=by
   have h1:y∘(cs.chartAt p).symm=f∘(c∘(cs.chartAt p).symm):=rfl;rw[h1,fderiv_comp _ f.differentiableAt i,f.fderiv]
  rw[F,f0];exact f.injective.comp (o p)
 obtain⟨v,Q⟩:=isCompact_univ.elim_finite_subcover (fun p:M=>(cs.chartAt p).source) (fun p=>(cs.chartAt p).open_source) (fun p _=>miU.mpr ⟨p,cs.mem_chart_source p⟩);let m:ℕ:=v.card;let P:Fin m≃v:=v.equivFin.symm;let s:Fin m->M:=fun j=>(P j).1;have t:(Set.univ:Set M)⊆⋃j:Fin m,(cs.chartAt (s j)).source:=(by intro p _;rcases miU2.mp (Q (smu p)) with ⟨q,Z,c0⟩;exact miU.mpr ⟨P.symm ⟨q,Z⟩,by simpa[s] using c0⟩);obtain⟨w,z⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ (fun j:Fin m=>(cs.chartAt (s j)).source) (fun j=>(cs.chartAt (s j)).open_source) t
 refine⟨N,y,m,s,fun j p=>w j p,u,l,k,fun j p=>w.nonneg j p,
  fun p=>by rw[<-finsum_eq_sum_of_fintype];exact w.sum_eq_one (smu p),
  fun j=>z j,
  fun q j=>by
   have d:=(w j).contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓡 n) (x:=q));rwa[contMDiffOn_iff_contDiffOn] at d⟩
section FieldsConstruction
variable {n:ℕ} {M:Type} [TS M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M]
 (S:AffineSubspace J (O n))
lemma t9 (j:InvAff n M S){b c p:M}(f:p∈(chM n b).source)(i:p∈(chM n c).source) : ∃U:Set (O n),iO U/\chM n b p∈U/\U⊆((chM n b).symm.trans (chM n c)).source/\∃a:O n≃ᵃ[J]O n,Set.EqOn ((chM n b).symm.trans (chM n c)) a U/\a '' (S:Set (O n))=S/\fderiv J ((chM n b).symm.trans (chM n c)) (chM n b p) =
     a.linear.toContinuousLinearMap:=by
 let e:=(chM n b).symm.trans (chM n c);have q:chM n b p∈e.source:=(by refine⟨(chM n b).map_source f,?_⟩;change cMs n b (chM n b p)∈(chM n c).source;rw[(chM n b).left_inv f];exact i);obtain⟨U,d,k,h,a,g,o⟩:=j b c (chM n b p) q;refine⟨U,d,k,h,a,g,o,?_⟩;have l:(e:O n->O n) =ᶠ[𝓝 (chM n b p)] a :=eEm (d.mem_nhds k) g;rw[l.fderiv_eq,(t2 a _).fderiv]
lemma u2 (h2:InvAff n M S){x0:O n}{Pp:O n→L[J]O n}{m:ℕ}{e:Fin m->M}{w:Fin m->M->J}{Xc:M->M->O n}{ρ:M->J}{xR:M->J}(k:∀p,ρ p=∑j:Fin m,w j p*(if p∈(chM n (e j)).source then ‖Pp (chM n (e j) p-x0)‖^2 else 0))(z:∀p,xR p=fderiv J (ρ∘cMs n p) (chM n p p) (Xc p p))(d:∀q:M,∀j:Fin m,CDO J ∞ (w j∘cMs n q) (chM n q).target)(r:∀q:M,∀p∈(chM n q).source,Pp (Xc q p)=Pp (chM n q p-x0))(W:∀ (t Q p:M),p∈(chM n t).source->p∈(chM n Q).source->fderiv J ((chM n t).symm.trans (chM n Q)) (chM n t p) (Xc t p)=Xc Q p)(g:∀ (q:M) (j:Fin m) (x:O n) (_:x∈(chM n q).target),(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\(∀y∈U,w j (cMs n q y)=0))\/(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\∃a:O n≃ᵃ[J]O n,a '' (S:Set (O n))=S/\(∀y∈U,cMs n q y∈(chM n (e j)).source/\chM n (e j) (cMs n q y)=a y/\fderiv J ((chM n (e j)).symm.trans (chM n q)) (chM n (e j) (cMs n q y))=a.symm.linear.toContinuousLinearMap)))(p:M) : xR p=2*ρ p+∑j:Fin m,(fderiv J (w j∘cMs n p) (chM n p p) (Xc p p)) *
   (if p∈(chM n (e j)).source then ‖Pp (chM n (e j) p-x0)‖^2 else 0):=by
 let b:Fin m->OPH M (O n):=fun j=>chM n (e j);let x:=chM n p p;have R:=mcs (O n) p;have hx:=(chM n p).map_source R;have f1:=(chM n p).left_inv R;let fj:Fin m->O n->J:=fun j y =>w j (cMs n p y) *(if cMs n p y∈(b j).source then ‖Pp (b j (cMs n p y)-x0)‖^2 else 0)
 have v:∀j:Fin m,HasFDerivAt (fj j) ((if p∈(b j).source then ‖Pp (b j p-x0)‖^2 else 0) •fderiv J (w j∘cMs n p) x +w j p•(if p∈(b j).source then fderiv J (fun y=>if cMs n p y∈(b j).source then
      ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x else 0)) x:=by
  intro j;rcases g p j x hx with ⟨U,c,i,_,s⟩ | ⟨U,c,i,_,a,_,l⟩
  . have h3:(w j∘cMs n p) =ᶠ[𝓝 x] (fun _=>(0:J)) :=eEm (c.mem_nhds i) s
    have h4:fj j =ᶠ[𝓝 x] (fun _=>(0:J)) :=
     eEm (c.mem_nhds i) fun y hy=>by dsimp only[fj];rw[s y hy,zM]
    have h0:w j p=0:=(by rw[<-f1];exact s x i);rw[h0,h3.fderiv_eq,fderiv_const_apply (0:J),smul_zero,zs,az];exact (hasFDerivAt_const (0:J) x).congr_of_eventuallyEq h4
  . have h7:HasFDerivAt (w j∘cMs n p) (fderiv J (w j∘cMs n p) x) x :=(((d p j).contDiffAt ((chM n p).open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h:(fun y=>if cMs n p y∈(b j).source then ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) =ᶠ[𝓝 x] (fun y=>inner J (Pp (a y-x0)) (Pp (a y-x0))) :=
     eEm (c.mem_nhds i) fun y hy=>by
      rcases l y hy with ⟨Y,f2,_⟩;rw[if_pos Y,f2,real_inner_self_eq_norm_sq]
    have h5:CDA J ∞ (fun y=>Pp (a y-x0)) x :=Pp.contDiff.contDiffAt.comp x ((t1 a).contDiffAt.sub contDiffAt_const);have u:DA J (fun y=>if cMs n p y∈(b j).source then ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x :=((h5.inner J h5).differentiableAt (by simp)).congr_of_eventuallyEq h;have f:p∈(b j).source:=f1 ▸ (l x i).1;have Z:=h7.mul u.hasFDerivAt
    have G : w j (cMs n p x) •fderiv J (fun y=>if cMs n p y∈(b j).source then ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x +(if cMs n p x∈(b j).source then ‖Pp (b j (cMs n p x)-x0)‖^2 else 0) •fderiv J (w j∘cMs n p) x =(if p∈(b j).source then ‖Pp (b j p-x0)‖^2 else 0) •fderiv J (w j∘cMs n p) x +w j p•(if p∈(b j).source then fderiv J (fun y=>if cMs n p y∈(b j).source then
        ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x else 0):=by
     rw[f1,if_pos f,if_pos f,add_comm]
    rw[<-G];exact Z
 have F:HasFDerivAt (ρ∘cMs n p) (∑j:Fin m,((if p∈(b j).source then ‖Pp (b j p-x0)‖^2 else 0) •fderiv J (w j∘cMs n p) x +w j p•(if p∈(b j).source then fderiv J (fun y=>if cMs n p y∈(b j).source then
      ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x else 0))) x:=by
  have i0:ρ∘cMs n p=∑j:Fin m,fj j:=(by funext y;simp only[Function.comp_apply,k,fj,Finset.sum_apply];rfl);rw[i0];exact HasFDerivAt.sum fun j _=>v j
 have f0:xR p=∑j:Fin m,((fderiv J (w j∘cMs n p) x (Xc p p)) *(if p∈(b j).source then ‖Pp (b j p-x0)‖^2 else 0) +w j p*(if p∈(b j).source then fderiv J (fun y=>if cMs n p y∈(b j).source then
     ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x (Xc p p) else 0)):=by
  rw[z p,F.fderiv,ContinuousLinearMap.sum_apply];apply fsc0;intro j _;simp only[ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  split_ifs <;> simp <;> ring
 rw[f0,sAd,add_comm];congr 1;rw[k p,mul_sum];apply fsc0;intro j _
 by_cases f:p∈(b j).source
 . rw[if_pos f,if_pos f];obtain⟨U,c,i,X,a,P,_,c0⟩:=t9 S h2 R f
   have h:(fun y=>if cMs n p y∈(b j).source then ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) =ᶠ[𝓝 x]
     (fun y=>inner J (Pp (a y-x0)) (Pp (a y-x0))):=by
    filter_upwards [c.mem_nhds i] with y hy
    have h1:cMs n p y∈(b j).source:=(X hy).2;have f2:b j (cMs n p y)=a y:=P hy;rw[if_pos h1,f2,real_inner_self_eq_norm_sq]
   have h6:HasFDerivAt (fun y=>Pp (a y-x0)) (Pp.comp a.linear.toContinuousLinearMap) x :=(Pp.hasFDerivAt (x:=a x-x0)).comp x ((t2 a x).sub_const x0);have o:=h6.inner J h6
   have T:fderiv J (fun y=>if cMs n p y∈(b j).source then ‖Pp (b j (cMs n p y)-x0)‖^2 else 0) x (Xc p p) =
     2*inner J (Pp (a x-x0)) (Pp (a.linear (Xc p p))):=by
    rw[h.fderiv_eq,o.fderiv];simp only[clca,prod_apply,fderivInnerCLM_apply];change inner J (Pp (a x-x0)) (Pp (a.linear (Xc p p))) +inner J (Pp (a.linear (Xc p p))) (Pp (a x-x0))=_;rw[real_inner_comm (Pp (a.linear (Xc p p))) (Pp (a x-x0))];ring
   have i1:a x=b j p:=(by have:=(P i).symm;dsimp only[trans_apply] at this;rwa[(chM n p).left_inv R] at this);have V:a.linear (Xc p p)=Xc (e j) p:=(by change a.linear.toContinuousLinearMap (Xc p p)=Xc (e j) p;rw[<-c0];exact W p (e j) p R f);rw[T,i1,V,r (e j) p f,real_inner_self_eq_norm_sq];ring
 . rw[if_neg f,if_neg f];ring
lemma u3 {x0:O n}{Pp:O n→L[J]O n}{m:ℕ}{c0:Fin m->M}{w:Fin m->M->J}{ρ:M->J}(i:∀p,ρ p=∑j:Fin m,w j p*(if p∈(chM n (c0 j)).source then ‖Pp (chM n (c0 j) p-x0)‖^2 else 0))(X:∀j p,0<=w j p)(g:∀p,∑j:Fin m,w j p=1)(c:∀q:M,∀j:Fin m,CDO J ∞ (w j∘cMs n q) (chM n q).target)(o:∀y:O n,Pp (Pp y)=Pp y)(Q:∀y:O n,‖Pp y‖<=‖y‖)(h:∀ (a:O n≃ᵃ[J]O n),a '' (S:Set (O n))=S->(∀y:O n,Pp (a.linear (Pp y))=Pp (a.linear y))/\(∀y:O n,Pp (a y-x0)=Pp (a.linear (Pp (y-x0)))))(s:∀ (q:M) (j:Fin m) (x:O n) (_:x∈(chM n q).target),(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\(∀y∈U,w j (cMs n q y)=0))\/(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\∃a:O n≃ᵃ[J]O n,a '' (S:Set (O n))=S/\(∀y∈U,cMs n q y∈(chM n (c0 j)).source/\chM n (c0 j) (cMs n q y)=a y/\fderiv J ((chM n (c0 j)).symm.trans (chM n q)) (chM n (c0 j) (cMs n q y))=a.symm.linear.toContinuousLinearMap)))(b:M) : ∃C c₁ c₂ r:J,0 < C/\0 < c₁/\0 < c₂/\0 < r/\ball (chM n b b) r⊆(chM n b).target/\(∀x∈ball (chM n b b) r,c₁*‖Pp (x-x0)‖^2<=ρ (cMs n b x)/\ρ (cMs n b x)<=c₂*‖Pp (x-x0)‖^2)/\(∀x∈ball (chM n b b) r,∀y∈ball (chM n b b) r,∀t∈Icc (0:J) 1,ρ (cMs n b y) ≤ t^2*ρ (cMs n b x) +C*(‖y-x‖*‖Pp (y-x0)‖^2 +‖Pp (y-x0)-t•Pp (x-x0)‖ *
          (‖Pp (y-x0)‖+t*‖Pp (x-x0)‖))):=by
 let h6:Fin m->OPH M (O n):=fun j=>chM n (c0 j);let xc:=chM n b b;have R:=(chM n b).map_source (mcs (O n) b)
 have d:∀j:Fin m,∃U:Set (O n),iO U/\xc∈U/\U⊆(chM n b).target/\((∀y∈U,w j (cMs n b y)=0)\/(∃a:O n≃ᵃ[J]O n,a '' (S:Set (O n))=S/\∀y∈U,cMs n b y∈(h6 j).source/\
      h6 j (cMs n b y)=a y)):=fun j=>by
  rcases s b j xc R with ⟨U,h1,h2,h3,h4⟩ | ⟨U,h1,h2,h3,a,t0,h4⟩
  . exact⟨U,h1,h2,h3,Or.inl h4⟩
  . exact⟨U,h1,h2,h3,Or.inr ⟨a,t0,fun y hy=>⟨(h4 y hy).1,(h4 y hy).2.1⟩⟩⟩
 let Uall:Set (O n):=(chM n b).target∩⋂ j:Fin m,cc (d j);have P:iO Uall:=(chM n b).open_target.inter (isOpen_iInter_of_finite fun j=>(ccs (d j)).1);have h7:xc∈Uall:=⟨R,Set.mem_iInter.mpr fun j=>(ccs (d j)).2.1⟩;obtain⟨r0,T,p1⟩:=mOi.mp P xc h7;let r:J:=r0/2;have f0:0 < r:=half_pos T;have e:closedBall xc r⊆Uall :=(Metric.closedBall_subset_ball (half_lt_self T)).trans p1;have f1:ball xc r⊆(chM n b).target :=Metric.ball_subset_closedBall.trans (e.trans Set.inter_subset_left)
 have F:∀j:Fin m,∃L:J,0<=L/\∀x∈ball xc r,∀y∈ball xc r,
    |w j (cMs n b y)-w j (cMs n b x)|<=L*‖y-x‖:=by
  intro j;have i0:ContinuousOn (fun y=>‖fderiv J (w j∘cMs n b) y‖) (closedBall xc r):=(by intro y hy;have u1:y∈(chM n b).target:=(e hy).1;have hd:CDA J ∞ (w j∘cMs n b) y :=(c b j).contDiffAt ((chM n b).open_target.mem_nhds u1);have y6:(1:WithTop ℕ∞)+1<=∞:=(by exact WithTop.coe_le_coe.mpr le_top);exact (continuous_norm.continuousAt.comp (hd.fderiv_right (m:=1) y6).continuousAt).continuousWithinAt);obtain⟨yM,_,ha⟩:=(isCompact_closedBall xc r).exists_isMaxOn (Metric.nonempty_closedBall.mpr f0.le) i0;let L:J:=max (‖fderiv J (w j∘cMs n b) yM‖) 0;refine⟨L,le_max_right _ _,fun x hx y hy=>?_⟩;have Y:∀z∈ball xc r,DA J (w j∘cMs n b) z:=fun z hz =>((c b j).contDiffAt ((chM n b).open_target.mem_nhds (f1 hz))).differentiableAt (by simp);have hf:∀z∈ball xc r,‖fderiv J (w j∘cMs n b) z‖<=L:=fun z hz =>(ha (bscb hz)).trans (le_max_left _ _);have z0:=(convex_ball xc r).norm_image_sub_le_of_norm_fderiv_le Y hf hx hy;simpa[Real.norm_eq_abs] using z0
 have k:∀j:Fin m,∃ (A:O n→L[J]O n) (cj:J),0 < cj/\(∀y∈ball xc r,w j (cMs n b y) *(if cMs n b y∈(h6 j).source then ‖Pp (h6 j (cMs n b y)-x0)‖^2 else 0) =w j (cMs n b y)*‖A (Pp (y-x0))‖^2)/\
   (∀v:O n,cj*‖Pp v‖<=‖A (Pp v)‖):=by
  intro j;rcases (ccs (d j)).2.2.2 with y0 | ⟨a,t0,r1⟩
  . refine⟨Pp,1,one_pos,fun y hy=>?_,fun v=>by rw[oM,o]⟩;have y5:y∈cc (d j):=Set.mem_iInter.mp (e (bscb hy)).2 j;rw[y0 y y5,zM,zM]
  . let A:O n→L[J]O n:=Pp.comp a.linear.toContinuousLinearMap
    have i1:a.symm '' (S:Set (O n))=S:=by
     ext z;simp only[Set.mem_image];constructor
     . rintro⟨w0,hwS,rfl⟩;have h1:a (a.symm w0)∈a '' (S:Set (O n)):=(by rw[t0];simpa using hwS);rcases h1 with ⟨u,hb,hu⟩;exact a.injective hu ▸ hb
     . intro z9;have h1:a z∈(S:Set (O n)):=(by rw[<-t0];exact Set.mem_image_of_mem a z9);exact⟨a z,h1,a.symm_apply_apply z⟩
    have v0:∀v:O n,Pp (a.symm.linear (A (Pp v)))=Pp v:=fun v=>(by dsimp only[A,clca];rw[(h a.symm i1).1];change Pp (a.linear.symm (a.linear (Pp v)))=Pp v;rw[a.linear.symm_apply_apply,o]);let K:J:=‖a.symm.linear.toContinuousLinearMap‖+1;have h5:0 < K:=(by positivity);refine⟨A,K⁻¹,inv_pos.mpr h5,fun y hy=>?_,fun v=>?_⟩
    . have y5:y∈cc (d j):=Set.mem_iInter.mp (e (bscb hy)).2 j;rcases r1 y y5 with ⟨y1,hg⟩;rw[if_pos y1,hg,(h a t0).2 y];rfl
    . have h1:‖Pp v‖<=‖a.symm.linear.toContinuousLinearMap‖*‖A (Pp v)‖:=by
       calc ‖Pp v‖=‖Pp (a.symm.linear (A (Pp v)))‖:=by rw[v0 v]
         _<=‖a.symm.linear.toContinuousLinearMap (A (Pp v))‖:=Q _
         _<=‖a.symm.linear.toContinuousLinearMap‖*‖A (Pp v)‖:=lOn _ _
      have h2:‖Pp v‖<=K*‖A (Pp v)‖:=(by nlinarith [nn (A (Pp v))]);rw[inv_mul_le_iff₀ h5];linarith
 let A:Fin m->(O n→L[J]O n):=fun j=>cc (k j);let cj:Fin m->J:=fun j=>cc (ccs (k j));have p2:∀j,0 < cj j:=fun j=>(ccs (ccs (k j))).1;have Z:=fun j=>(ccs (ccs (k j))).2.1;have y4:=fun j=>(ccs (ccs (k j))).2.2;let Lw:Fin m->J:=fun j=>cc (F j);have f2:∀j,0<=Lw j:=fun j=>(ccs (F j)).1;have r2:=fun j=>(ccs (F j)).2
 have G:(univ:Fs (Fin m)).Nonempty:=by
  have:∑j:Fin m,w j b=1:=g b
  by_contra h0;rw[not_nonempty_iff_eq_empty] at h0;rw[h0,sum_empty] at this;norm_num at this
 let V:J:=univ.inf' G cj;have W:0 < V:=(lt_inf'_iff G).mpr fun j _=>p2 j;let Amax:J:=univ.sup' G (fun j=>‖A j‖)+1;have x9:0 < Amax:=(by obtain⟨y7,y3⟩:=G;have:=(nn (A y7)).trans (Finset.le_sup' (fun j=>‖A j‖) y3);linarith);have f:∀j:Fin m,‖A j‖<=Amax:=fun j =>(Finset.le_sup' (fun l=>‖A l‖) (mu j)).trans (by linarith);let Lsum:J:=∑j:Fin m,Lw j;have i2:0<=Lsum:=sum_nonneg fun j _=>f2 j;let C:J:=(Lsum+1)*Amax^2;refine⟨C,V^2,Amax^2,r,by positivity,by positivity,by positivity,f0,f1,?_,?_⟩
 . intro x hx
   have u0:ρ (cMs n b x) =
     ∑j:Fin m,w j (cMs n b x)*‖A j (Pp (x-x0))‖^2:=by
    rw[i];exact fsc rfl fun j _=>Z j x hx
   rw[u0];constructor
   . calc V^2*‖Pp (x-x0)‖^2
       = ∑j:Fin m,w j (cMs n b x)*(V*‖Pp (x-x0)‖)^2:=by rw[<-sum_mul,g];ring
      _<=∑j:Fin m,w j (cMs n b x)*‖A j (Pp (x-x0))‖^2:=by apply sLs;intro j _;apply mll _ (X j _);have y6:V*‖Pp (x-x0)‖<=‖A j (Pp (x-x0))‖ :=(mlr (inf'_le cj (mu j)) (nn _)).trans (y4 j (x-x0));nlinarith [mNn W.le (nn (Pp (x-x0)))]
   . calc ∑j:Fin m,w j (cMs n b x)*‖A j (Pp (x-x0))‖^2
       ≤∑j:Fin m,w j (cMs n b x)*(Amax*‖Pp (x-x0)‖)^2:=by apply sLs;intro j _;apply mll _ (X j _);have y6:‖A j (Pp (x-x0))‖<=Amax*‖Pp (x-x0)‖ :=(lOn (A j) _).trans (mlr (f j) (nn _));nlinarith [nn (A j (Pp (x-x0)))]
      _=Amax^2*‖Pp (x-x0)‖^2:=by rw[<-sum_mul,g];ring
 . intro x hx y hy t ht
   have y9:ρ (cMs n b x) =
     ∑j:Fin m,w j (cMs n b x)*‖A j (Pp (x-x0))‖^2:=by
    rw[i];exact fsc rfl fun j _=>Z j x hx
   have y8:ρ (cMs n b y) =
     ∑j:Fin m,w j (cMs n b y)*‖A j (Pp (y-x0))‖^2:=by
    rw[i];exact fsc rfl fun j _=>Z j y hy
   rw[y8,y9,mul_sum];set u:=Pp (x-x0);set v:=Pp (y-x0)
   have z4:∑j:Fin m,w j (cMs n b y)*‖A j v‖^2 -∑j:Fin m,t^2*(w j (cMs n b x)*‖A j u‖^2) =∑j:Fin m,(w j (cMs n b y)-w j (cMs n b x))*‖A j v‖^2 +
     ∑j:Fin m,w j (cMs n b x)*(‖A j v‖^2-t^2*‖A j u‖^2):=by
    rw[<-sSd,<-sAd];apply fsc0;intro j _;ring
   have z3:∑j:Fin m,(w j (cMs n b y)-w j (cMs n b x))*‖A j v‖^2 ≤
     Lsum*Amax^2*(‖y-x‖*‖v‖^2):=by
    calc ∑j:Fin m,(w j (cMs n b y)-w j (cMs n b x))*‖A j v‖^2
        ≤∑j:Fin m,(Lw j*‖y-x‖)*(Amax^2*‖v‖^2):=by apply sLs;intro j _;have h1:w j (cMs n b y)-w j (cMs n b x)<=Lw j*‖y-x‖ :=(le_abs_self _).trans (r2 j x hx y hy);have h2:‖A j v‖<=Amax*‖v‖ :=(lOn (A j) v).trans (mlr (f j) (nn v));have h3:‖A j v‖^2<=Amax^2*‖v‖^2:=(by nlinarith [nn (A j v)]);have h4:0<=Lw j*‖y-x‖:=mNn (f2 j) (nn _);nlinarith [sq_nonneg ‖A j v‖]
      _=Lsum*Amax^2*(‖y-x‖*‖v‖^2):=by dsimp only[Lsum];rw[sum_mul,sum_mul];apply fsc0;intro j _;ring
   have z2:∑j:Fin m,w j (cMs n b x)*(‖A j v‖^2-t^2*‖A j u‖^2) ≤
     Amax^2*(‖v-t•u‖*(‖v‖+t*‖u‖)):=by
    have y2:∀j:Fin m,‖A j v‖^2-t^2*‖A j u‖^2 ≤
      Amax^2*(‖v-t•u‖*(‖v‖+t*‖u‖)):=fun j=>by
     have Y:‖A j v‖-t*‖A j u‖<=Amax*‖v-t•u‖:=(by have h1:‖A j v‖-‖A j (t•u)‖<=‖A j v-A j (t•u)‖:=norm_sub_norm_le _ _;have h2:‖A j (t•u)‖=t*‖A j u‖:=(by rw[ms,nSm,rNn ht.1]);have h3:‖A j v-A j (t•u)‖=‖A j (v-t•u)‖:=(by rw[<-mB]);have h4:‖A j (v-t•u)‖<=Amax*‖v-t•u‖ :=(lOn (A j) _).trans (mlr (f j) (nn _));linarith);have p0:‖A j v‖+t*‖A j u‖<=Amax*(‖v‖+t*‖u‖):=(by have h1:‖A j v‖<=Amax*‖v‖ :=(lOn (A j) v).trans (mlr (f j) (nn v));have h2:‖A j u‖<=Amax*‖u‖ :=(lOn (A j) u).trans (mlr (f j) (nn u));nlinarith [ht.1]);have z1:‖A j v‖^2-t^2*‖A j u‖^2=(‖A j v‖-t*‖A j u‖)*(‖A j v‖+t*‖A j u‖):=(by ring);rw[z1]
     calc (‖A j v‖-t*‖A j u‖)*(‖A j v‖+t*‖A j u‖)
         ≤(Amax*‖v-t•u‖)*(‖A j v‖+t*‖A j u‖) :=mlr Y (add_nonneg (nn _) (mNn ht.1 (nn _)))
       _<=(Amax*‖v-t•u‖)*(Amax*(‖v‖+t*‖u‖)):=mll p0 (by positivity)
       _=Amax^2*(‖v-t•u‖*(‖v‖+t*‖u‖)):=by ring
    calc ∑j:Fin m,w j (cMs n b x)*(‖A j v‖^2-t^2*‖A j u‖^2)
        ≤∑j:Fin m,w j (cMs n b x)*(Amax^2*(‖v-t•u‖*(‖v‖+t*‖u‖))) :=sLs fun j _=>mll (y2 j) (X j _)
      _=Amax^2*(‖v-t•u‖*(‖v‖+t*‖u‖)):=by rw[<-sum_mul,g,oM]
   have z6:Lsum*Amax^2<=C:=(by dsimp only[C];nlinarith [sq_nonneg Amax]);have z5:Amax^2<=C:=(by dsimp only[C];nlinarith [sq_nonneg Amax,i2]);have z8:0<=‖y-x‖*‖v‖^2:=(by positivity);have z7:0<=‖v-t•u‖*(‖v‖+t*‖u‖) :=mNn (nn _) (add_nonneg (nn _) (mNn ht.1 (nn _)));nlinarith
lemma u4 (hj:InvAff n M S){x0:O n}{Pp:O n→L[J]O n}{m N:ℕ}{ι:M->(Fin N->J)}{h5:Fin m->M}{w:Fin m->M->J}{Xc:M->M->O n}{y3:M->(Fin N->J)}{V xR:M->J}(y7:∀p,∑j:Fin m,w j p=1)(d:∀q:M,∀j:Fin m,CDO J ∞ (w j∘cMs n q) (chM n q).target)(k:∀q:M,CDO J ∞ (fun y=>Xc q (cMs n q y)) (chM n q).target)(i2:∀q:M,∀p∈(chM n q).source,Function.Injective (fderiv J (ι∘cMs n q) (chM n q p)))(f2:∀p,y3 p=fderiv J (ι∘cMs n p) (chM n p p) (Xc p p))(z1:∀ (h7 y4 p:M),p∈(chM n h7).source->p∈(chM n y4).source->fderiv J ((chM n h7).symm.trans (chM n y4)) (chM n h7 p) (Xc h7 p)=Xc y4 p)(hrc:Continuous V)(hrn:∀p,0<=V p)(hr0:∀p,V p=0<->chM n p p∈S)(s:∀p,y3 p=0<->chM n p p∈S)(h3:∀ (a:O n≃ᵃ[J]O n),a '' (S:Set (O n))=S->(∀y:O n,Pp (a.linear (Pp y))=Pp (a.linear y))/\(∀y:O n,Pp (a y-x0)=Pp (a.linear (Pp (y-x0)))))(R:∀ (q:M) (j:Fin m) (x:O n) (_:x∈(chM n q).target),(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\(∀y∈U,w j (cMs n q y)=0))\/(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\∃a:O n≃ᵃ[J]O n,a '' (S:Set (O n))=S/\(∀y∈U,cMs n q y∈(chM n (h5 j)).source/\chM n (h5 j) (cMs n q y)=a y/\fderiv J ((chM n (h5 j)).symm.trans (chM n q)) (chM n (h5 j) (cMs n q y))=a.symm.linear.toContinuousLinearMap)))(P:∀p:M,xR p=2*V p+∑j:Fin m,(fderiv J (w j∘cMs n p) (chM n p p) (Xc p p)) *(if p∈(chM n (h5 j)).source then ‖Pp (chM n (h5 j) p-x0)‖^2 else 0))(hlq:∀b:M,chM n b b∈S->∃C i c₂ r:J,0 < C/\0 < i/\0 < c₂/\0 < r/\ball (chM n b b) r⊆(chM n b).target/\(∀x∈ball (chM n b b) r,i*‖Pp (x-x0)‖^2<=V (cMs n b x)/\V (cMs n b x)<=c₂*‖Pp (x-x0)‖^2)/\(∀x∈ball (chM n b b) r,∀y∈ball (chM n b b) r,∀t∈Icc (0:J) 1,V (cMs n b y) ≤ t^2*V (cMs n b x) +C*(‖y-x‖*‖Pp (y-x0)‖^2 +‖Pp (y-x0)-t•Pp (x-x0)‖ *(‖Pp (y-x0)‖+t*‖Pp (x-x0)‖)))) :
  ∃e0:J,0 < e0/\∀p:M,V p<=2*e0->V p<=xR p:=by
 let o:Fin m->OPH M (O n):=fun j=>chM n (h5 j);have hh:(1:WithTop ℕ∞)+1<=∞:=(by exact WithTop.coe_le_coe.mpr le_top)
 have f:∀b:M,chM n b b∈S->
   ∃W:Set M,iO W/\b∈W/\∀p∈W,V p<=xR p:=by
  intro b h6;obtain⟨_,i,_,r0,_,f1,_,Z,_,z9,_⟩:=hlq b h6;let xc:=chM n b b;have Q:=mcs (O n) b
  have c:∀j:Fin m,∃rj:J,0 < rj/\rj<=r0/\∀y∈ball xc rj,
     |(fderiv J (w j∘cMs n b) y (Xc b (cMs n b y))) *(if cMs n b y∈(o j).source then ‖Pp (o j (cMs n b y)-x0)‖^2 else 0)| ≤
      (i/((m:J)+1))*‖Pp (y-x0)‖^2:=by
   intro j
   rcases R b j xc ((chM n b).map_source Q) with
    ⟨U,e,i1,_,z5⟩ | ⟨U,e,i1,_,a,qd,w0⟩
   . obtain⟨rj,p1,p0⟩:=mOi.mp e xc i1;refine⟨min rj r0,lt_min p1 Z,min_le_right _ _,fun y hy=>?_⟩;have hl:(w j∘cMs n b) =ᶠ[𝓝 y] (fun _=>(0:J)) :=eEm (e.mem_nhds (p0 (bsb (min_le_left _ _) hy))) z5;rw[hl.fderiv_eq,fderiv_const_apply (0:J)];simp;positivity
   . let A:O n→L[J]O n:=Pp.comp a.linear.toContinuousLinearMap;let y5:J:=‖A‖^2+1;have y0:0 < y5:=(by positivity);let δ:J:=i/(((m:J)+1)*y5);have Y:0 < δ:=(by positivity);have hk:Xc b (cMs n b xc)=0:=(by rw[(chM n b).left_inv Q];apply i2 b b Q;rw[mz,<-f2 b];exact (s b).mpr h6)
     have i0:CA (fun y =>
       fderiv J (w j∘cMs n b) y (Xc b (cMs n b y))) xc :=
      (((d b j).contDiffAt ((chM n b).open_target.mem_nhds ((chM n b).map_source Q))).fderiv_right (m:=1) hh).continuousAt.clm_apply ((k b).contDiffAt ((chM n b).open_target.mem_nhds ((chM n b).map_source Q))).continuousAt
     have z8:fderiv J (w j∘cMs n b) xc (Xc b (cMs n b xc))=0:=(by rw[hk,mz]);obtain⟨r1,F,t0⟩:=mOi.mp e xc i1;obtain⟨r2,p2,y8⟩:=Metric.continuousAt_iff.mp i0 δ Y;refine⟨min (min r1 r2) r0,lt_min (lt_min F p2) Z,min_le_right _ _,fun y hy=>?_⟩;have hx:y∈U:=t0 (bsb ((min_le_left _ _).trans (min_le_left _ _)) hy);have hw:dist y xc < r2:=mmb.mp (bsb ((min_le_left _ _).trans (min_le_right _ _)) hy);have z0:|fderiv J (w j∘cMs n b) y (Xc b (cMs n b y))| < δ:=(by have:=y8 hw;rw[z8,Real.dist_eq,sZ] at this;exact this);rcases w0 y hx with ⟨z6,z3,_⟩;rw[if_pos z6,z3,(h3 a qd).2 y,abs_mul,abs_of_nonneg (sq_nonneg ‖Pp (a.linear (Pp (y-x0)))‖)];have qe:‖A (Pp (y-x0))‖^2<=y5*‖Pp (y-x0)‖^2:=(by have h1:‖A (Pp (y-x0))‖<=‖A‖*‖Pp (y-x0)‖:=lOn A _;have h2:‖A (Pp (y-x0))‖^2<=‖A‖^2*‖Pp (y-x0)‖^2:=(by nlinarith [nn (A (Pp (y-x0)))]);dsimp only[y5];nlinarith [sq_nonneg ‖Pp (y-x0)‖])
     calc |fderiv J (w j∘cMs n b) y (Xc b (cMs n b y))| *
           ‖A (Pp (y-x0))‖^2
         ≤ δ*(y5*‖Pp (y-x0)‖^2):=mul_le_mul z0.le qe (sq_nonneg _) Y.le
       _=(i/((m:J)+1))*‖Pp (y-x0)‖^2:=by dsimp only[δ];field_simp[y0.ne']
  have h4:(univ:Fs (Fin m)).Nonempty:=by
   have:∑j:Fin m,w j b=1:=y7 b
   by_contra h0;rw[not_nonempty_iff_eq_empty] at h0;rw[h0,sum_empty] at this;norm_num at this
  let r1:J:=univ.inf' h4 (fun j=>cc (c j));have F:0 < r1:=(lt_inf'_iff h4).mpr fun j _=>(ccs (c j)).1;have y9:r1<=r0:=(by obtain⟨hf,ha⟩:=h4;exact (inf'_le (fun j=>cc (c j)) ha).trans (ccs (c hf)).2.1);let W:Set M:=(chM n b).source∩(chM n b)⁻¹' ball xc r1;have x9:iO W:=(chM n b).continuousOn.isOpen_inter_preimage (chM n b).open_source mob;refine⟨W,x9,⟨Q,mem_ball_self F⟩,fun p ⟨u,c0⟩=>?_⟩;let y:=chM n b p;have z7:y∈ball xc r0:=bsb y9 c0;have ho:cMs n b y=p:=(chM n b).left_inv u;have y6:i*‖Pp (y-x0)‖^2<=V p:=ho ▸ (z9 y z7).1
  have u1:∀j:Fin m,fderiv J (w j∘cMs n p) (chM n p p) (Xc p p) =
    fderiv J (w j∘cMs n b) y (Xc b p):=by
   intro j;obtain⟨U,e,i1,z2,a,y1,_,hd⟩:=t9 S hj u (mcs (O n) p)
   have qb:(w j∘cMs n b) =ᶠ[𝓝 y] (w j∘cMs n p)∘a:=by
    filter_upwards [e.mem_nhds i1] with z hz
    have hg:cMs n b z∈(chM n p).source:=(z2 hz).2;have qc:chM n p (cMs n b z)=a z:=y1 hz;change w j (cMs n b z)=w j (cMs n p (a z));rw[<-qc,(chM n p).left_inv hg]
   have z3:a y=chM n p p:=(by have:=(y1 i1).symm;dsimp only[trans_apply] at this;rwa[(chM n b).left_inv u] at this);have v0:DA J (w j∘cMs n p) (a y):=(by rw[z3];exact ((d p j).contDiffAt ((chM n p).open_target.mem_nhds ((chM n p).map_source (mcs (O n) p)))).differentiableAt (by simp));have hv:=t2 a y;rw[qb.fderiv_eq,fderiv_comp _ v0 hv.differentiableAt,hv.fderiv,z3,clca,<-hd,z1 b p p u (mcs (O n) p)]
  have u0:|∑j:Fin m,(fderiv J (w j∘cMs n p) (chM n p p) (Xc p p)) *
    (if p∈(o j).source then ‖Pp (o j p-x0)‖^2 else 0)|<=V p:=by
   calc |∑j:Fin m,(fderiv J (w j∘cMs n p) (chM n p p) (Xc p p)) *
         (if p∈(o j).source then ‖Pp (o j p-x0)‖^2 else 0)|
       ≤∑j:Fin m,|(fderiv J (w j∘cMs n p) (chM n p p) (Xc p p)) *(if p∈(o j).source then ‖Pp (o j p-x0)‖^2 else 0)|:=Finset.abs_sum_le_sum_abs _ _
     _<=∑j:Fin m,(i/((m:J)+1))*‖Pp (y-x0)‖^2:=by apply sLs;intro j _;rw[u1 j,<-ho];exact (ccs (c j)).2.2 y (bsb (inf'_le (fun l=>cc (c l)) (mu j)) c0)
     _=(m:J)*((i/((m:J)+1))*‖Pp (y-x0)‖^2):=by rw[sCo,cUn,ccf,nsmul_eq_mul]
     _<=i*‖Pp (y-x0)‖^2:=by have hb:(m:J)/((m:J)+1)<=1:=(div_le_one (by positivity)).mpr (by linarith);have h1:(m:J)*(i/((m:J)+1))=((m:J)/((m:J)+1))*i:=(by ring);rw[<-mul_assoc,h1];exact mlr (mul_le_of_le_one_left f1.le hb) (sq_nonneg _)
     _<=V p:=y6
  have qf:=(abs_le.mp u0).1;rw[P p];linarith
 let Ugood:Set M:=⋃ (b:M) (G:chM n b b∈S),cc (f b G);have T:iO Ugood :=isOpen_iUnion fun b=>isOpen_iUnion fun G=>(ccs (f b G)).1;have v:∀p∈Ugood,V p<=xR p:=fun p hp=>(by rcases miU2.mp hp with ⟨b,G,qa⟩;exact (ccs (f b G)).2.2 p qa)
 by_cases y2:(Ugoodᶜ:Set M).Nonempty
 . obtain⟨g,X,f0⟩:=T.isClosed_compl.isCompact.exists_isMinOn y2 hrc.continuousOn;have z4:0 < V g:=(by apply lt_of_le_of_ne (hrn g);intro h0;have hr:chM n g g∈S:=(hr0 g).mp h0.symm;exact X (miU2.mpr ⟨g,hr,(ccs (f g hr)).2.1⟩));refine⟨V g/3,by linarith,fun p hp=>?_⟩
   by_cases hq:p∈Ugood
   . exact v p hq
   . exfalso;have qg:V g<=V p:=f0 hq;linarith
 . refine⟨1,one_pos,fun p _=>v p (by by_contra h;exact y2 ⟨p,h⟩)⟩
lemma u5 (hk:0 < finrank J S.direction)(wj:finrank J S.direction < n)(P:InvAff n M S) :
  let V:=S.direction;let Pp:O n→L[J]O n:=Vᗮ.subtypeL.comp Vᗮ.orthogonalProjection
  ∃ (x0:O n) (_:x0∈S) (N:ℕ) (ι:M->(Fin N->J)) (Xc:M->M->O n) (Q:M->(Fin N->J)) (T:M->J) (xR:M->J) (e0:J),0 < e0/\Topology.IsClosedEmbedding ι/\Continuous Q/\Continuous T/\Continuous xR/\(∀p,0<=T p)/\(∀p,T p=0<->chM n p p∈S)/\(∀p,Q p=0<->chM n p p∈S)/\(∃p,0 < T p)/\(∀p,T p<=2*e0->T p<=xR p)/\(∀q:M,CDO J 3 (ι∘cMs n q) (chM n q).target/\CDO J 3 (T∘cMs n q) (chM n q).target/\CDO J 3 (fun x=>Xc q (cMs n q x)) (chM n q).target/\(∀p∈(chM n q).source,Function.Injective (fderiv J (ι∘cMs n q) (chM n q p))/\Q p=fderiv J (ι∘cMs n q) (chM n q p) (Xc q p)/\xR p=fderiv J (T∘cMs n q) (chM n q p) (Xc q p)/\Pp (Xc q p)=Pp (chM n q p-x0)))/\(∀f:M,chM n f f∈S->∃C c₁ c₂ r:J,0 < C/\0 < c₁/\0 < c₂/\0 < r/\ball (chM n f f) r⊆(chM n f).target/\(∀x∈ball (chM n f f) r,c₁*‖Pp (x-x0)‖^2<=T (cMs n f x)/\T (cMs n f x)<=c₂*‖Pp (x-x0)‖^2)/\(∀x∈ball (chM n f f) r,∀y∈ball (chM n f f) r,∀t∈Icc (0:J) 1,T (cMs n f y) ≤ t^2*T (cMs n f x) +C*(‖y-x‖*‖Pp (y-x0)‖^2 +‖Pp (y-x0)-t•Pp (x-x0)‖ *
            (‖Pp (y-x0)‖+t*‖Pp (x-x0)‖)))):=by
 intro V Pp;obtain⟨x0,hx1⟩:=t3 S hk;have i:∀y:O n,Pp y=0<->y∈V:=fun y=>(by change (Vᗮ.orthogonalProjection y:O n)=0<->y∈V;rw[ZeroMemClass.coe_eq_zero,Submodule.orthogonalProjection_eq_zero_iff,orthogonal_orthogonal]);have v0:∀y:O n,Pp (Pp y)=Pp y:=fun y=>(by change (Vᗮ.orthogonalProjection (Vᗮ.orthogonalProjection y:O n):O n)=_;rw[oPs];rfl);have x9:∀y:O n,y-Pp y∈V:=fun y=>(by rw[<-i,mB,v0,sS]);have y4:∀y:O n,‖Pp y‖<=‖y‖:=fun y=>(by exact Vᗮ.norm_orthogonalProjection_apply_le y)
 have Z:∀ (a:O n≃ᵃ[J]O n),a '' (S:Set (O n))=S->(∀y:O n,Pp (a.linear (Pp y))=Pp (a.linear y))/\
   (∀y:O n,Pp (a y-x0)=Pp (a.linear (Pp (y-x0)))):=by
  intro a qg;obtain⟨z9,_,y2⟩:=t6 S hx1 qg;have h1:∀y:O n,Pp (a.linear (Pp y))=Pp (a.linear y):=fun y=>(by rw[<-sub_eq_zero,<-mB,<-mB,i];have vs:Pp y-y∈V:=(by have:=V.neg_mem (x9 y);simpa using this);exact z9 _ vs);refine⟨h1,fun y=>?_⟩;have qq:a y-x0=a.linear (y-x0)+(a x0-x0):=(by have vy:=a.map_vadd x0 (y-x0);rw[vadd_eq_add,vadd_eq_add,sub_add_cancel] at vy;rw[vy];abel);rw[qq,ma,(i _).mpr y2,az,h1]
 obtain⟨N,ι,m,wb,w,hf,o,y8,y0,p1,y5,g⟩ :=t8 (inferInstance:ChartedSpace (O n) M) (fun p q x hx=>by
   obtain⟨U,h1,h2,h3,a,h4,_⟩:=P p q x hx;exact⟨U,h1,h2,h3,a,h4⟩)
 let d:Fin m->OPH M (O n):=fun j=>chM n (wb j);have F:∀j p,p∉(d j).source->w j p=0:=fun j p hp=>(by by_contra hne;exact hp (y5 j (subset_tsupport _ hne)))
 have r0:∀q:M,∀p∈(chM n q).source,
   Function.Injective (fderiv J (ι∘cMs n q) (chM n q p)):=by
  intro q p hp;have u0:=mcs (O n) p;obtain⟨U,e,qt,f2,a,z,_,_⟩:=t9 S P hp u0
  have y1:ι∘cMs n q =ᶠ[𝓝 (chM n q p)]
    (ι∘cMs n p)∘a:=by
   filter_upwards [e.mem_nhds qt] with y hy
   have h5:cMs n q y∈(chM n p).source:=(f2 hy).2;have i2:chM n p (cMs n q y)=a y:=z hy;change ι (cMs n q y)=ι (cMs n p (a y));rw[<-i2,(chM n p).left_inv h5]
  have qw:a (chM n q p)=chM n p p:=(by have:=(z qt).symm;dsimp only[trans_apply] at this;rwa[(chM n q).left_inv hp] at this);have X:DA J (ι∘cMs n p) (a (chM n q p)):=(by rw[qw];exact ((o p).contDiffAt ((chM n p).open_target.mem_nhds ((chM n p).map_source u0))).differentiableAt (by simp));have y7:=t2 a (chM n q p);rw[y1.fderiv_eq,fderiv_comp _ X y7.differentiableAt,y7.fderiv,qw];exact (y8 p).comp a.linear.injective
 let Xc:M->M->O n:=fun q p =>∑j:Fin m,w j p •(if p∈(d j).source then fderiv J ((d j).symm.trans (chM n q)) (d j p) (Pp (d j p-x0)) else 0);let Q:M->(Fin N->J):=fun p =>fderiv J (ι∘cMs n p) (chM n p p) (Xc p p);let T:M->J:=fun p =>∑j:Fin m,w j p*(if p∈(d j).source then ‖Pp (d j p-x0)‖^2 else 0);let xR:M->J:=fun p =>fderiv J (T∘cMs n p) (chM n p p) (Xc p p)
 have c0:∀q:M,∀p∈(chM n q).source,
   Pp (Xc q p)=Pp (chM n q p-x0):=by
  intro q p i1;dsimp only[Xc];rw[mS]
  have qy:∀j:Fin m,Pp (w j p•(if p∈(d j).source then fderiv J ((d j).symm.trans (chM n q)) (d j p) (Pp (d j p-x0))
    else 0))=w j p•Pp (chM n q p-x0):=by
   intro j
   by_cases G:p∈(d j).source
   . rw[if_pos G,ms];obtain⟨U,_,W,_,a,z,qg,z5⟩:=t9 S P G i1;rw[z5];have wh:=(Z a qg).2 (d j p);have qp:a (d j p)=chM n q p:=(by have:=(z W).symm;dsimp only[trans_apply] at this;rwa[(d j).left_inv G] at this);change w j p•Pp (a.linear (Pp (d j p-x0)))=_;rw[<-wh,qp]
   . rw[F j p G,zs,zs,mz]
  simp_rw[qy];rw[<-sum_smul,p1 p,os]
 have p2:∀ (Y w0 p:M),p∈(chM n Y).source->p∈(chM n w0).source->fderiv J ((chM n Y).symm.trans (chM n w0)) (chM n Y p) (Xc Y p) =
    Xc w0 p:=by
  intro Y w0 p qb qa;obtain⟨U12,z1,vn,_,qi,hr,_,vd⟩:=t9 S P qb qa;dsimp only[Xc];rw[mS];apply fsc0;intro j _
  by_cases G:p∈(d j).source
  . rw[if_pos G,if_pos G,ms];congr 1;obtain⟨Uj1,z0,qu,hb,p0,y6,_,vc⟩:=t9 S P G qb;obtain⟨Uj2,y9,vl,_,qh,hq,_,vb⟩:=t9 S P G qa;rw[vd,vc,vb]
    have qr:((qi:O n->O n)∘p0) =ᶠ[𝓝 (d j p)] qh:=by
     have vf:CA (p0:O n->O n) (d j p):=(t1 p0).continuous.continuousAt;have qx:p0 (d j p)=chM n Y p:=(by have:=(y6 qu).symm;dsimp only[trans_apply] at this;rwa[(d j).left_inv G] at this);have vr:p0⁻¹' U12∈𝓝 (d j p):=vf.preimage_mem_nhds (qx ▸ z1.mem_nhds vn)
     filter_upwards [z0.mem_nhds qu,y9.mem_nhds vl,vr] with y vw wd vk
     have h5:(d j).symm y∈(chM n Y).source:=(hb vw).2;have h1:p0 y=chM n Y ((d j).symm y):=(y6 vw).symm;have h2:qh y=chM n w0 ((d j).symm y):=(hq wd).symm;have h3:qi (p0 y)=chM n w0 (cMs n Y (p0 y)):=(hr vk).symm;change qi (p0 y)=qh y;rw[h3,h1,(chM n Y).left_inv h5,h2]
    have ho:qi.linear.toContinuousLinearMap.comp p0.linear.toContinuousLinearMap =
      qh.linear.toContinuousLinearMap:=by
     rw[← ((t2 qi (p0 (d j p))).comp (d j p) (t2 p0 (d j p))).fderiv,qr.fderiv_eq,(t2 qh (d j p)).fderiv]
    exact DFunLike.congr_fun ho _
  . rw[F j p G,zs,zs,mz]
 have u:∀ (q:M) (j:Fin m) (x:O n) (_:x∈(chM n q).target),(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\(∀y∈U,w j (cMs n q y)=0))\/(∃U:Set (O n),iO U/\x∈U/\U⊆(chM n q).target/\∃a:O n≃ᵃ[J]O n,a '' (S:Set (O n))=S/\(∀y∈U,cMs n q y∈(d j).source/\d j (cMs n q y)=a y/\fderiv J ((d j).symm.trans (chM n q)) (d j (cMs n q y)) =
       a.symm.linear.toContinuousLinearMap)):=by
  intro q j x hx;let p:=cMs n q x
  by_cases G:p∈(d j).source
  . right
    have i1:p∈(chM n q).source:=(chM n q).map_target hx;have we:chM n q p=x:=(chM n q).right_inv hx;obtain⟨U1,hd,qe,f1,a,z,qg,_⟩:=t9 S P i1 G;rw[we] at qe;obtain⟨V1,u1,vm,_,b,qd,_,_⟩:=t9 S P G i1;have z6:a x=d j p:=(by have:=(z qe).symm;dsimp only[trans_apply] at this;exact this);let U:Set (O n):=U1∩(a⁻¹' V1);have e:iO U:=hd.inter (u1.preimage (t1 a).continuous);have W:x∈U:=⟨qe,by rw[Set.mem_preimage,z6];exact vm⟩
    have qo:((b:O n->O n)∘a) =ᶠ[𝓝 x] id:=by
     filter_upwards [e.mem_nhds W] with y hy
     have h5:cMs n q y∈(d j).source:=(f1 hy.1).2;have vp:y∈(chM n q).target:=(f1 hy.1).1;have h1:a y=d j (cMs n q y):=(z hy.1).symm;have h2:b (a y)=chM n q ((d j).symm (a y)):=(qd hy.2).symm;change b (a y)=y;rw[h2,h1,(d j).left_inv h5,(chM n q).right_inv vp]
    have qn:b.linear.toContinuousLinearMap=a.symm.linear.toContinuousLinearMap:=(by have vg:b.linear.toContinuousLinearMap.comp a.linear.toContinuousLinearMap=ContinuousLinearMap.id J (O n):=(by rw[← ((t2 b (a x)).comp x (t2 a x)).fderiv,qo.fderiv_eq,fderiv_id]);apply ContinuousLinearMap.ext;intro v;have h1:=DFunLike.congr_fun vg (a.linear.symm v);simp only[clca,ContinuousLinearMap.id_apply] at h1;change b.linear (a.linear (a.linear.symm v))=a.linear.symm v at h1;rw[a.linear.apply_symm_apply] at h1;exact h1);refine⟨U,e,W,fun y hy=>(f1 hy.1).1,a,qg,fun y hy=>?_⟩;have i2:d j (cMs n q y)=a y:=z hy.1;refine⟨(f1 hy.1).2,i2,?_⟩;rw[i2];have ve:(((d j).symm.trans (chM n q):O n->O n)) =ᶠ[𝓝 (a y)] b :=eEm (u1.mem_nhds hy.2) qd;rw[ve.fderiv_eq,(t2 b (a y)).fderiv,qn]
  . left
    have qz:p∉tsupport (w j):=fun h=>G (y5 j h);let U:Set (O n):=(chM n q).target∩cMs n q⁻¹' (tsupport (w j))ᶜ;have e:iO U :=(chM n q).continuousOn_symm.isOpen_inter_preimage (chM n q).open_target (isClosed_tsupport _).isOpen_compl
    refine⟨U,e,⟨hx,qz⟩,Set.inter_subset_left,fun y hy=>by
     by_contra hne;exact hy.2 (subset_tsupport _ hne)⟩
 have k:∀q:M,CDO J ∞ (T∘cMs n q) (chM n q).target:=by
  intro q x hx
  have r1:CDA J ∞ (T∘cMs n q) x:=by
   have wi:(T∘cMs n q)=fun y =>∑j:Fin m,w j (cMs n q y) *(if cMs n q y∈(d j).source then ‖Pp (d j (cMs n q y)-x0)‖^2 else 0):=rfl;rw[wi];refine ContDiffAt.sum fun j _=>?_;rcases u q j x hx with ⟨U,e,W,_,z2⟩ | ⟨U,e,W,_,a,_,r2⟩
   . exact (contDiffAt_const (c:=(0:J))).congr_of_eventuallyEq (eEm (e.mem_nhds W) fun y hy=>by rw[z2 y hy,zM])
   . have y1:(fun y=>w j (cMs n q y) *(if cMs n q y∈(d j).source then ‖Pp (d j (cMs n q y)-x0)‖^2 else 0)) =ᶠ[𝓝 x] (fun y=>w j (cMs n q y)*inner J (Pp (a y-x0)) (Pp (a y-x0))) :=
      eEm (e.mem_nhds W) fun y hy=>by
       rcases r2 y hy with ⟨z3,i2,_⟩;rw[if_pos z3,i2,real_inner_self_eq_norm_sq]
     have vi:CDA J ∞ (w j∘cMs n q) x :=(g q j).contDiffAt ((chM n q).open_target.mem_nhds hx);have qs:CDA J ∞ (fun y=>Pp (a y-x0)) x :=Pp.contDiff.contDiffAt.comp x ((t1 a).contDiffAt.sub contDiffAt_const);exact (vi.mul (qs.inner J qs)).congr_of_eventuallyEq y1
  exact r1.contDiffWithinAt
 have s:∀q:M,
   CDO J ∞ (fun y=>Xc q (cMs n q y)) (chM n q).target:=by
  intro q x hx
  have r1:CDA J ∞ (fun y=>Xc q (cMs n q y)) x:=by
   refine ContDiffAt.sum fun j _=>?_;rcases u q j x hx with ⟨U,e,W,_,z2⟩ | ⟨U,e,W,_,a,_,r2⟩
   . exact (contDiffAt_const (c:=(0:O n))).congr_of_eventuallyEq (eEm (e.mem_nhds W) fun y hy=>by rw[z2 y hy,zs])
   . have y1:(fun y=>w j (cMs n q y) •(if cMs n q y∈(d j).source then fderiv J ((d j).symm.trans (chM n q)) (d j (cMs n q y)) (Pp (d j (cMs n q y)-x0)) else 0)) =ᶠ[𝓝 x] (fun y=>w j (cMs n q y) •a.symm.linear.toContinuousLinearMap (Pp (a y-x0))) :=
      eEm (e.mem_nhds W) fun y hy=>by
       rcases r2 y hy with ⟨z3,i2,z5⟩;rw[if_pos z3,z5,i2]
     have vi:CDA J ∞ (w j∘cMs n q) x :=(g q j).contDiffAt ((chM n q).open_target.mem_nhds hx);have qs:CDA J ∞ (fun y=>a.symm.linear.toContinuousLinearMap (Pp (a y-x0))) x :=a.symm.linear.toContinuousLinearMap.contDiff.contDiffAt.comp x (Pp.contDiff.contDiffAt.comp x ((t1 a).contDiffAt.sub contDiffAt_const));exact (vi.smul qs).congr_of_eventuallyEq y1
  exact r1.contDiffWithinAt
 have f0:∀ (q p:M),p∈(chM n q).source->
   Q p=fderiv J (ι∘cMs n q) (chM n q p) (Xc q p):=by
  intro q p i1;have u0:=mcs (O n) p;obtain⟨U,e,W,f2,a,z,_,z5⟩:=t9 S P i1 u0
  have y1:(ι∘cMs n q) =ᶠ[𝓝 (chM n q p)]
    (ι∘cMs n p)∘a:=by
   filter_upwards [e.mem_nhds W] with y hy
   have h5:cMs n q y∈(chM n p).source:=(f2 hy).2;have i2:chM n p (cMs n q y)=a y:=z hy;change ι (cMs n q y)=ι (cMs n p (a y));rw[<-i2,(chM n p).left_inv h5]
  have z6:a (chM n q p)=chM n p p:=(by have:=(z W).symm;dsimp only[trans_apply] at this;rwa[(chM n q).left_inv i1] at this);have X:DA J (ι∘cMs n p) (a (chM n q p)):=(by rw[z6];exact ((o p).contDiffAt ((chM n p).open_target.mem_nhds ((chM n p).map_source u0))).differentiableAt (by simp));have y7:=t2 a (chM n q p);rw[y1.fderiv_eq,fderiv_comp _ X y7.differentiableAt,y7.fderiv,z6,clca,<-z5,p2 q p p i1 u0]
 have i0:∀ (q p:M),p∈(chM n q).source->
   xR p=fderiv J (T∘cMs n q) (chM n q p) (Xc q p):=by
  intro q p i1;have u0:=mcs (O n) p;obtain⟨U,e,W,f2,a,z,_,z5⟩:=t9 S P i1 u0
  have y1:(T∘cMs n q) =ᶠ[𝓝 (chM n q p)]
    (T∘cMs n p)∘a:=by
   filter_upwards [e.mem_nhds W] with y hy
   have h5:cMs n q y∈(chM n p).source:=(f2 hy).2;have i2:chM n p (cMs n q y)=a y:=z hy;change T (cMs n q y)=T (cMs n p (a y));rw[<-i2,(chM n p).left_inv h5]
  have z6:a (chM n q p)=chM n p p:=(by have:=(z W).symm;dsimp only[trans_apply] at this;rwa[(chM n q).left_inv i1] at this);have X:DA J (T∘cMs n p) (a (chM n q p)):=(by rw[z6];exact ((k p).contDiffAt ((chM n p).open_target.mem_nhds ((chM n p).map_source u0))).differentiableAt (by simp));have y7:=t2 a (chM n q p);rw[y1.fderiv_eq,fderiv_comp _ X y7.differentiableAt,y7.fderiv,z6,clca,<-z5,p2 q p p i1 u0]
 have hrc:Continuous T:=by
  rw[continuous_iff_continuousAt];intro q;have ha:CA (T∘cMs n q) (chM n q q) :=((k q).contDiffAt ((chM n q).open_target.mem_nhds ((chM n q).map_source (mcs (O n) q)))).continuousAt;refine (ha.comp ((chM n q).continuousAt (mcs (O n) q))).congr ?_
  filter_upwards [(chM n q).open_source.mem_nhds (mcs (O n) q)] with p hp
  change T (cMs n q (chM n q p))=T p;rw[(chM n q).left_inv hp]
 have qv:(1:WithTop ℕ∞)+1<=∞:=(by change ((2:ℕ∞):WithTop ℕ∞)<=((⊤:ℕ∞):WithTop ℕ∞);exact WithTop.coe_le_coe.mpr le_top)
 have y3:Continuous Q:=by
  rw[continuous_iff_continuousAt];intro q;have h6:CA (fderiv J (ι∘cMs n q)) (chM n q q) :=(((o q).contDiffAt ((chM n q).open_target.mem_nhds ((chM n q).map_source (mcs (O n) q)))).fderiv_right (m:=1) qv).continuousAt;have h7:CA (fun y=>Xc q (cMs n q y)) (chM n q q) :=((s q).contDiffAt ((chM n q).open_target.mem_nhds ((chM n q).map_source (mcs (O n) q)))).continuousAt;refine ((h6.clm_apply h7).comp ((chM n q).continuousAt (mcs (O n) q))).congr ?_
  filter_upwards [(chM n q).open_source.mem_nhds (mcs (O n) q)] with p hp
  change fderiv J (ι∘cMs n q) (chM n q p) (Xc q (cMs n q (chM n q p)))=Q p;rw[(chM n q).left_inv hp,<-f0 q p hp]
 have hxrc:Continuous xR:=by
  rw[continuous_iff_continuousAt];intro q;have h6:CA (fderiv J (T∘cMs n q)) (chM n q q) :=(((k q).contDiffAt ((chM n q).open_target.mem_nhds ((chM n q).map_source (mcs (O n) q)))).fderiv_right (m:=1) qv).continuousAt;have h7:CA (fun y=>Xc q (cMs n q y)) (chM n q q) :=((s q).contDiffAt ((chM n q).open_target.mem_nhds ((chM n q).map_source (mcs (O n) q)))).continuousAt;refine ((h6.clm_apply h7).comp ((chM n q).continuousAt (mcs (O n) q))).congr ?_
  filter_upwards [(chM n q).open_source.mem_nhds (mcs (O n) q)] with p hp
  change fderiv J (T∘cMs n q) (chM n q p) (Xc q (cMs n q (chM n q p)))=xR p;rw[(chM n q).left_inv hp,<-i0 q p hp]
 have hrn:∀p,0<=T p:=fun p=>sum_nonneg fun j _ =>mNn (y0 j p) (by split_ifs <;> positivity)
 have hr0:∀p,T p=0<->chM n p p∈S:=by
  intro p;constructor
  . intro h0;have qj:∀j:Fin m,w j p*(if p∈(d j).source then ‖Pp (d j p-x0)‖^2 else 0)=0 :=fun j=>(Finset.sum_eq_zero_iff_of_nonneg (fun l _=>mNn (y0 l p) (by split_ifs <;> positivity))).mp h0 j (mu j)
    have hl:∃j:Fin m,0 < w j p:=by
     by_contra hall;push Not at hall
     have wa:∑j:Fin m,w j p=0:=sum_eq_zero fun j _=>lA (hall j) (y0 j p);linarith [p1 p]
    rcases hl with ⟨j,qc⟩;have G:p∈(d j).source:=(by by_contra h;rw[F j p h] at qc;linarith);have vz:=qj j;rw[if_pos G] at vz;have vj:Pp (d j p-x0)=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp vz).resolve_left qc.ne'));have va:d j p∈S:=(by have:=vAm ((i _).mp vj) hx1;simpa[vadd_eq_add] using this);exact (t4 S P G).mp va
  . intro vh;apply sum_eq_zero;intro j _
    by_cases G:p∈(d j).source
    . rw[if_pos G];have z4:d j p-x0∈V:=vMd ((t4 S P G).mpr vh) hx1;rw[(i _).mpr z4,norm_zero];ring
    . rw[if_neg G,mZ]
 have R:∀p,Q p=0<->chM n p p∈S:=by
  intro p;have vu:=r0 p p (mcs (O n) p);have hj:Q p=0<->Xc p p=0 :=⟨fun h0=>vu (by rw[mz];exact h0),fun h0=>by dsimp only[Q];rw[h0,mz]⟩;rw[hj];constructor
  . intro h0;have vj:Pp (chM n p p-x0)=0:=(by rw[<-c0 p p (mcs (O n) p),h0,mz]);have:=vAm ((i _).mp vj) hx1;simpa[vadd_eq_add] using this
  . intro vh;apply sum_eq_zero;intro j _
    by_cases G:p∈(d j).source
    . rw[if_pos G];have z4:d j p-x0∈V:=vMd ((t4 S P G).mpr vh) hx1;rw[(i _).mpr z4,mz,smul_zero]
    . rw[if_neg G,smul_zero]
 have hrp:∃p:M,0 < T p:=by
  obtain⟨q⟩:=(inferInstance:Ne0 M)
  by_cases vx:chM n q q∈S
  . have vv:V≠⊤:=fun vo=>(by have:finrank J S.direction=n:=(by change finrank J V=n;rw[vo,finrank_top];simp[O]);omega)
    obtain⟨v,hv⟩:∃v:O n,v∉V:=by by_contra hall;push Not at hall;exact vv (eq_top_iff.mpr fun v _=>hall v)
    have hw:v≠0:=fun h=>hv (h ▸ V.zero_mem);obtain⟨r,ql,qk⟩:=mOi.mp (chM n q).open_target (chM n q q) ((chM n q).map_source (mcs (O n) q));let t:J:=r/(2*‖v‖);have z8:0 < t:=div_pos ql (mul_pos two_pos (norm_pos_iff.mpr hw));let y:O n:=chM n q q+t•v;have z7:y∈(chM n q).target:=(by apply qk;rw[mmb,dEq];have vq:y-chM n q q=t•v:=(by simp[y]);rw[vq,nSm,rNn z8.le];dsimp only[t];field_simp[norm_ne_zero_iff.mpr hw];linarith);let p:M:=cMs n q y;have qm:p∈(chM n q).source:=(chM n q).map_target z7;have wg:chM n q p=y:=(chM n q).right_inv z7;have hg:y∉S:=fun wc=>(by have wf:t•v∈V:=(by simpa[y] using vMd wc vx);have:v=t⁻¹•(t•v):=(by rw[smul_smul,inv_mul_cancel₀ z8.ne',os]);exact hv (this ▸ V.smul_mem t⁻¹ wf));have hh:chM n p p∉S:=fun h=>hg (wg ▸ (t4 S P qm).mpr h);exact⟨p,lt_of_le_of_ne (hrn p) (Ne.symm (mt (hr0 p).mp hh))⟩
  . exact⟨q,lt_of_le_of_ne (hrn q) (Ne.symm (mt (hr0 q).mp vx))⟩
 have t0:∀p:M,xR p=2*T p+∑j:Fin m,(fderiv J (w j∘cMs n p) (chM n p p) (Xc p p)) *(if p∈(d j).source then ‖Pp (d j p-x0)‖^2 else 0) :=u2 S P (fun _=>rfl) (fun _=>rfl) g c0 p2 u;have hlq:∀f:M,chM n f f∈S->∃C c₁ c₂ r:J,0 < C/\0 < c₁/\0 < c₂/\0 < r/\ball (chM n f f) r⊆(chM n f).target/\(∀x∈ball (chM n f f) r,c₁*‖Pp (x-x0)‖^2<=T (cMs n f x)/\T (cMs n f x)<=c₂*‖Pp (x-x0)‖^2)/\(∀x∈ball (chM n f f) r,∀y∈ball (chM n f f) r,∀t∈Icc (0:J) 1,T (cMs n f y) ≤ t^2*T (cMs n f x) +C*(‖y-x‖*‖Pp (y-x0)‖^2 +‖Pp (y-x0)-t•Pp (x-x0)‖ *(‖Pp (y-x0)‖+t*‖Pp (x-x0)‖))) :=fun f _=>u3 S (fun _=>rfl) y0 p1 g v0 y4 Z u f
 obtain⟨e0,he0p,he0l⟩:=u4 S P p1 g s
  r0 (fun _=>rfl) p2 hrc hrn hr0 R Z u t0 hlq
 have qf:(3:WithTop ℕ∞)<=∞:=(by exact WithTop.coe_le_coe.mpr le_top);refine⟨x0,hx1,N,ι,Xc,Q,T,xR,e0,he0p,hf,y3,hrc,hxrc,hrn,hr0,R,hrp,he0l,fun q =>⟨(o q).of_le qf,(k q).of_le qf,(s q).of_le qf,fun p hp =>⟨r0 q p hp,f0 q p hp,i0 q p hp,c0 q p hp⟩⟩,hlq⟩
end FieldsConstruction
lemma u6 {N:ℕ}{Y U:Set (Fin N->J)}(g:ICp Y)(o:iO U)(f2:Y⊆U)(r:C(U,Y))(v:∀y:Y,r ⟨y.1,f2 y.2⟩=y) : (∀i,MF Q0 ((SC Y).H i))/\
  (∀i,N < i->SS ((SC Y).H i)):=by
 by_cases T:Y.Nonempty
 . have c:∀y∈Y,∃f0 > 0,ball y (2*f0)⊆U:=fun y F=>(by obtain⟨ε,h4,r0⟩:=mOi.mp o y (f2 F);exact⟨ε/2,half_pos h4,by rwa[mul_div_cancel₀ _ two_ne_zero]⟩);obtain⟨G,p⟩:=g.elim_finite_subcover (fun y:Y=>ball y.1 (cc (c y.1 y.2))) (fun _=>mob) (fun y F=>miU.mpr ⟨⟨y,F⟩,mem_ball_self (ccs (c y F)).1⟩);obtain⟨p2,V⟩:=T;have s:G.Nonempty:=(by rcases miU2.mp (p V) with ⟨q,c0,_⟩;exact⟨q,c0⟩);let ρ:J:=G.inf' s (fun q=>cc (c q.1 q.2));have d:0 < ρ:=(lt_inf'_iff s).mpr fun q _=>(ccs (c q.1 q.2)).1
   have n:∀y∈Y,ball y ρ⊆U:=by
    intro y F x hx;rcases miU2.mp (p F) with ⟨q,c0,h5⟩;have u0:=inf'_le (f:=fun q:Y=>cc (c q.1 q.2)) c0
    exact (ccs (c q.1 q.2)).2 (by
     calc dist x q.1<=dist x y+dist y q.1:=dist_triangle _ _ _
       _ < ρ+cc (c q.1 q.2):=add_lt_add hx h5
       _<=2*cc (c q.1 q.2):=by linarith)
   let h:J:=ρ/2;have hh:0 < h:=half_pos d;obtain⟨R,hR⟩:=g.isBounded.subset_closedBall (0:Fin N->J);let B:ℤ:=Nat.ceil ((max R 0)/h)+2;let h0:Fs (Fin N->ℤ):=piFinset fun _=>Finset.Icc (-B) B;let Q:Fs (Fin N->ℤ):=h0.filter (fun w=>(gC h w∩Y).Nonempty);let K:=fC Q h hh;have p0:Y⊆K.cr:=(by rw[r4];intro y F;let w:Fin N->ℤ:=fun k=>Int.floor (y k/h);have t:y∈gC h w:=fun k =>⟨(le_div_iff₀' hh).mp (Int.floor_le _),(div_le_iff₀' hh).mp (Int.lt_floor_add_one _).le⟩;have u:w∈h0:=(by rw[mem_piFinset];intro k;rw[Finset.mem_Icc];have i0:dist y 0<=R:=hR F;have h6:|y k|<=max R 0:=(by have h1:‖y k‖<=‖y‖:=norm_le_pi_norm y k;rw[Real.norm_eq_abs] at h1;have h2:‖y‖<=R:=(by simpa[dist_zero_right] using i0);exact h1.trans (h2.trans (le_max_left R 0)));have P:|y k/h|<=(max R 0)/h:=(by rw[abs_div,abs_of_pos hh];exact div_le_div_of_nonneg_right h6 hh.le);have h3:(max R 0)/h<=(Nat.ceil ((max R 0)/h):J):=Nat.le_ceil _;have W:(w k:J)<=B:=(by have h1:(w k:J)<=y k/h:=Int.floor_le _;have h2:y k/h<=(max R 0)/h:=(le_abs_self _).trans P;dsimp only[B];push_cast;linarith);have Z:(-B:J)<=(w k:J):=(by have h1:y k/h-1 < (w k:J):=Int.sub_one_lt_floor _;have h2:-((max R 0)/h)<=y k/h:=neg_le_of_abs_le P;dsimp only[B];push_cast;linarith);exact⟨by exact_mod_cast Z,by exact_mod_cast W⟩);exact miU2.mpr ⟨w,mfl.mpr ⟨u,⟨y,t,F⟩⟩,t⟩);have p1:K.cr⊆U:=(by rw[r4];intro x hx;rcases miU2.mp hx with ⟨w,i2,f1⟩;rcases (mfl.mp i2).2 with ⟨y,t,h7⟩;apply n y h7;rw[mmb,dist_pi_lt_iff d];intro k;have hx1:=(f1 k).1;have t0:=(f1 k).2;have r2:=(t k).1;have r1:=(t k).2;rw[Real.dist_eq,abs_lt];constructor <;> dsimp only[h] at*<;> linarith);let j:C(Y,K.cr):=⟨fun y=>⟨y.1,p0 y.2⟩,cs1 _⟩;let rK:C(K.cr,Y):=r.comp ⟨fun x=>⟨x.1,p1 x.2⟩,cs1 _⟩;have l:rK.comp j=cI Y :=ContinuousMap.ext fun y=>v y;have L:∀i,Function.Injective ((SC.m j).HM i):=fun i x y i1=>(by have h1:((SC.m rK).HM i) (((SC.m j).HM i) x) =((SC.m rK).HM i) (((SC.m j).HM i) y):=ca _ i1;have h2:∀z:(SC Y).H i,((SC.m rK).HM i) (((SC.m j).HM i) z)=z:=fun z=>(by change (((SC.m rK).HM i).comp ((SC.m j).HM i)) z=z;rw[<-QM.hc,<-SC.mc,l,SC.mi,QM.hi];rfl);rw[h2 x,h2 y] at h1;exact h1);constructor
   . intro i
     haveI:MF Q0 (K.ch.H i):=K.cf i
     have e:=leB (K.ts.HM i) (K.tb i)
     haveI:MF Q0 ((SC K.cr).H i):=Module.Finite.equiv e
     exact Module.Finite.of_injective ((SC.m j).HM i) (L i)
   . intro i hi
     haveI:SS (K.ch.H i):=K.cs hi
     have e:=leB (K.ts.HM i) (K.tb i)
     haveI:SS ((SC K.cr).H i):=e.symm.toEquiv.subsingleton
     exact⟨fun a b=>L i (sse _ _)⟩
 . haveI:IsEmpty Y:=⟨fun y=>T ⟨y.1,y.2⟩⟩
   exact⟨fun i=>by haveI:=SC.hm (X:=Y) i;infer_instance,fun i _=>SC.hm (X:=Y) i⟩
lemma u7 {X:Type}[TS X]{U V:Set X}(l:iO U)(j:iO V)(e:U∪V=Set.univ)(k:ℕ)(g:MF Q0 ((SC X).H (k+1)))(i:MF Q0 ((SC U).H k))(h:MF Q0 ((SC V).H k)) :
  MF Q0 ((SC (U∩V:Set X)).H k):=by
 have f:=m7 U V;have eC:=SB.HEquiv l j e (k+1)
 haveI:MF Q0 ((SB X U V).H (k+1)):=Module.Finite.equiv eC.symm
 haveI:MF Q0 (((SC U).prod (SC V)).H k):=by have eP:=QC.H_prod (SC U) (SC V) k;exact Module.Finite.equiv eP.symm
 have a:ker ((m3 U V).HM k)=range (f.delta k):=(f.eA k).symm
 haveI d:MF Q0 (ker ((m3 U V).HM k)):=by rw[a];infer_instance
 haveI b:MF Q0 (range ((m3 U V).HM k)):=inferInstance
 haveI c:MF Q0 ((SC (U∩V:Set X)).H k ⧸ ker ((m3 U V).HM k)) :=Module.Finite.equiv (LinearMap.quotKerEquivRange ((m3 U V).HM k)).symm
 exact Module.Finite.of_submodule_quotient (ker ((m3 U V).HM k))
lemma u8 {X:Type}[TS X]{d D:ℕ}(f:d<=D)(b:∀i,d < i->SS ((SC X).H i)) : eulerCharacteristic d X =
   ∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC X).H i):ℤ):=by
 unfold eulerCharacteristic
 have a:∀i∈frg (d+1),(-1:ℤ)^i*(finrank Q0 (((singularHomologyFunctor (ModuleCat Q0) i).obj (ModuleCat.of Q0 Q0)).obj (TopCat.of X)):ℤ) =
   (-1:ℤ)^i*(finrank Q0 ((SC X).H i):ℤ):=fun i _=>by
  rw[(SC.hs X i).finrank_eq]
 rw[fsc rfl a];refine sum_subset (range_mono (Nat.succ_le_succ f)) fun i hi c=>?_;have e:d < i:=(by rw[mRg] at hi c;omega)
 haveI:SS ((SC X).H i):=b i e
 rw[fZs];simp
lemma u9 {X Y:Type}[TS X][TS Y](e:Hq0 X Y) : (∀i,finrank Q0 ((SC X).H i)=finrank Q0 ((SC Y).H i))/\(∀i,MF Q0 ((SC X).H i)<->MF Q0 ((SC Y).H i))/\
  (∀i,SS ((SC X).H i)<->SS ((SC Y).H i)):=by
 refine⟨fun i=>(SC.he e i).finrank_eq,fun i=>⟨fun _=>Module.Finite.equiv (SC.he e i),fun _=>Module.Finite.equiv (SC.he e i).symm⟩,fun i=>⟨fun _=>(SC.he e i).symm.toEquiv.subsingleton,fun _=>(SC.he e i).toEquiv.subsingleton⟩⟩
def v1 {X Y:Type}[TS X][TS Y](h:X≃ₜY):Hq0 X Y where
 toFun:=⟨h,h.continuous⟩
 invFun:=⟨h.symm,h.symm.continuous⟩
 left_inv:=⟨ContinuousMap.Homotopy.refl _ |>.cast (by ext x;simp) rfl⟩
 right_inv:=⟨ContinuousMap.Homotopy.refl _ |>.cast (by ext y;simp) rfl⟩
def v2 {X:Type}[TS X]{A:Set X}(H:C(uI×X,X))(f:∀x,H (0,x)=x)(e:∀x,H (1,x)∈A)(b:∀a:A,H (1,a.1)=a.1) : Hq0 X A where
 toFun:=⟨fun x=>⟨H (1,x),e x⟩,(H.continuous.comp (cc0.prodMk cid)).subtype_mk _⟩
 invFun:=⟨val,csv⟩
 left_inv:=⟨{
  toFun:=fun p=>H (⟨1-p.1.1,by have:=p.1.2;constructor <;> linarith [this.1,this.2]⟩,p.2)
  continuous_toFun:=H.continuous.comp (((cc0.sub (cc1 cf1)).subtype_mk _).prodMk cf2)
  map_zero_left:=fun x=>by
   have c:(⟨1-(0:J),by norm_num⟩:uI)=1:=se (by norm_num);change H (⟨1-0,_⟩,x)=H (1,x);rw[c]
  map_one_left:=fun x=>by
   have d:(⟨1-(1:J),by norm_num⟩:uI)=0:=se (by norm_num);change H (⟨1-1,_⟩,x)=x;rw[d,f] }⟩
 right_inv:=⟨ContinuousMap.Homotopy.refl _ |>.cast (ContinuousMap.ext fun a=>se (b a).symm) rfl⟩
lemma v3 {E:Type*}[NormedAddCommGroup E][NormedSpace J E][FiniteDimensional J E](a:E≃L[J]E)(L:E→L[J]E)(e:‖L-(a:E→L[J]E)‖*‖(a.symm:E→L[J]E)‖ < 1) :
  ∃Le:E≃L[J]E,(Le:E→L[J]E)=L:=by
 have b:Function.Injective L:=by
  rw[injective_iff_map_eq_zero];intro v g
  by_contra hv0
  have f:0 < ‖v‖:=norm_pos_iff.mpr hv0
  have i:‖v‖<=‖(a.symm:E→L[J]E)‖*‖(L-(a:E→L[J]E)) v‖:=by
   have c:a.symm ((L-(a:E→L[J]E)) v)=-v:=(by simp[g])
   calc ‖v‖=‖-v‖:=(norm_neg v).symm
     _=‖a.symm ((L-(a:E→L[J]E)) v)‖:=by rw[c]
     _<=‖(a.symm:E→L[J]E)‖*‖(L-(a:E→L[J]E)) v‖ :=
           lOn (a.symm:E→L[J]E) _
  have h:‖(L-(a:E→L[J]E)) v‖<=‖L-(a:E→L[J]E)‖*‖v‖ :=lOn _ _
  have j:‖v‖<=(‖L-(a:E→L[J]E)‖*‖(a.symm:E→L[J]E)‖)*‖v‖:=by
   calc ‖v‖<=‖(a.symm:E→L[J]E)‖*(‖L-(a:E→L[J]E)‖*‖v‖) :=
         i.trans (mll h (nn _))
     _=(‖L-(a:E→L[J]E)‖*‖(a.symm:E→L[J]E)‖)*‖v‖:=by ring
  nlinarith
 have d:Bijective L.toLinearMap:=⟨b,LinearMap.injective_iff_surjective.mp b⟩;let Le:E≃L[J]E:=(leB L.toLinearMap d).toContinuousLinearEquiv;exact⟨Le,by ext v;rfl⟩
lemma v4 {m d:ℕ}{Y:Set (O m)}{x a:O m}(n:∀y∈Y,‖x-a‖<=‖x-y‖){b:O d->O m}{r:J}(z:0 < r)(h:b 0=a)(k:∀u∈ball (0:O d) r,b u∈Y)(c:DA J b 0)(w:O d) :
  inner J (x-a) (fderiv J b 0 w)=0:=by
 let g:J->J:=fun t=>inner J (x-b (t•w)) (x-b (t•w))
 have e:IsLocalMin g 0:=by
  by_cases v:w=0
  . filter_upwards with t;simp[g,v]
  . have j:ball (0:J) (r/‖w‖)∈𝓝 (0:J) :=ball_mem_nhds 0 (div_pos z (norm_pos_iff.mpr v))
    filter_upwards [j] with t ht
    have q:t•w∈ball (0:O d) r:=(by rw[mmb,dist_zero_right,nSm,Real.norm_eq_abs];have p:|t| < r/‖w‖:=(by simpa[mmb,Real.dist_eq] using ht);exact (lt_div_iff₀ (norm_pos_iff.mpr v)).mp p);dsimp only[g];rw[real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,zs,h];exact pow_le_pow_left₀ (nn _) (n (b (t•w)) (k _ q)) 2
 have i:HD (fun t:J=>t•w) w 0:=(by simpa using (hasDerivAt_id (0:J)).smul_const w);have f:HD (fun t:J=>x-b (t•w)) (-(fderiv J b 0 w)) 0:=(by have p:HD (fun t:J=>b (t•w)) (fderiv J b 0 w) 0:=(by have o:(0:J)•w=0:=zs J w;have hc:=(o ▸ c.hasFDerivAt).comp_hasDerivAt (0:J) i;rw[o] at hc;exact hc);have l:HD (fun t:J=>x-b (t•w)) (0-fderiv J b 0 w) 0 :=(hasDerivAt_const (0:J) x).sub p;rwa[zero_sub] at l)
 have F:HD g (-(2*inner J (x-a) (fderiv J b 0 w))) 0:=by
  have p:=f.inner J f
  have s:inner J (x-b ((0:J)•w)) (-(fderiv J b 0 w)) +inner J (-(fderiv J b 0 w)) (x-b ((0:J)•w)) =
    -(2*inner J (x-a) (fderiv J b 0 w)):=by
   rw[zs,h,inner_neg_right,inner_neg_left,real_inner_comm (fderiv J b 0 w) (x-a)];ring
  rwa[s] at p
 have G:deriv g 0=0:=e.deriv_eq_zero;rw[F.deriv] at G;linarith
lemma v5 {m d:ℕ}{ord:ℕ}(qu:1<=ord){Y:Set (O m)}(hd:ICp Y)(hb:∀a∈Y,∃ (g:J) (n:O d->O m) (hw:Set (O m)),0 < g/\iO hw/\a∈hw/\n 0=a/\CDO J ((ord+1:ℕ):WithTop ℕ∞) n (ball (0:O d) g)/\Function.Injective (fderiv J n 0)/\(∀u∈ball (0:O d) g,n u∈Y)/\(∀u0:J,0 < u0->u0<=g->∃δ > 0,Y∩ball a δ⊆n '' ball (0:O d) u0)) : ∃ (f0:Set (O m)) (w:O m->O m),iO f0/\Y⊆f0/\CDO J (ord:WithTop ℕ∞) w f0/\(∀x∈f0,w x∈Y)/\(∀y∈Y,w y=y)/\
   (∀x∈f0,∀y∈Y,‖x-w x‖<=‖x-y‖):=by
 by_cases hr:Y.Nonempty
 ·
  have s:∀a∈Y,∃ (δ:J) (Z:O m->O m),0 < δ/\CDO J (ord:WithTop ℕ∞) Z (ball a δ)/\
     (∀x∈ball a δ,∀y∈Y,(∀z∈Y,‖x-y‖<=‖x-z‖)->y=Z x):=by
   intro a hk;obtain⟨g,n,hw,P,_,_,qi,qk,qb,qr,z3⟩:=hb a hk;let eD:O d≃L[J](Fin d->J):=eE (Fin d) J;let b:Fin d->O d:=fun i=>EuclideanSpace.single i (1:J);let H:O m×O d->O m×O d:=fun p =>(p.1,eD.symm (fun i=>inner J (p.1-n p.2) (fderiv J n p.2 (b i))));have o:(ord:WithTop ℕ∞)≠0:=(by intro h0;have h1:ord=0:=(by exact_mod_cast h0);omega);have qh:((ord:ℕ):WithTop ℕ∞)+1<=((ord+1:ℕ):WithTop ℕ∞):=(by exact_mod_cast le_rfl);have k:∀u∈ball (0:O d) g,CDA J ((ord+1:ℕ):WithTop ℕ∞) n u:=fun u hu =>qk.contDiffAt (isOpen_ball.mem_nhds hu);have R:∀u∈ball (0:O d) g,CDA J (ord:WithTop ℕ∞) (fderiv J n) u:=fun u hu =>(k u hu).fderiv_right (m:=(ord:WithTop ℕ∞)) qh
   have G:∀x:O m,∀u∈ball (0:O d) g,
     CDA J (ord:WithTop ℕ∞) H (x,u):=fun x u hu=>by
    have h1:CDA J (ord:WithTop ℕ∞) (fun p:O m×O d=>p.1) (x,u) :=contDiffAt_fst;have z4:CDA J (ord:WithTop ℕ∞) n u :=(k u hu).of_le (by exact_mod_cast Nat.le_succ ord);have qs:CDA J (ord:WithTop ℕ∞) (fun p:O m×O d=>p.1-n p.2) (x,u) :=contDiffAt_fst.sub (z4.comp (x,u) contDiffAt_snd)
    have ha:CDA J (ord:WithTop ℕ∞)
      (fun p:O m×O d=>fun i:Fin d=>inner J (p.1-n p.2) (fderiv J n p.2 (b i))) (x,u):=by
     apply contDiffAt_pi.mpr;intro i;have qz:CDA J (ord:WithTop ℕ∞) (fun p:O m×O d=>fderiv J n p.2 (b i)) (x,u) :=((ContinuousLinearMap.apply J (O m) (b i)).contDiff.contDiffAt.comp _ ((R u hu).comp (x,u) contDiffAt_snd));exact qs.inner J qz
    exact h1.prodMk (eD.symm.contDiff.contDiffAt.comp _ ha)
   let c:O d→L[J]O m:=fderiv J n 0
   let DH:(O m×O d)→L[J](O m×O d) :=
    (ContinuousLinearMap.fst J (O m) (O d)).prod (eD.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i =>(innerSL J (c (b i))).comp (ContinuousLinearMap.fst J (O m) (O d) -c.comp (ContinuousLinearMap.snd J (O m) (O d)))))
   have y1:HasFDerivAt H DH (a,0):=by
    have u1:HasFDerivAt n c 0 :=((k 0 (mem_ball_self P)).differentiableAt (by exact_mod_cast Nat.succ_ne_zero ord)).hasFDerivAt;have z6:HasFDerivAt (fun p:O m×O d=>p.1-n p.2) (ContinuousLinearMap.fst J (O m) (O d)-c.comp (ContinuousLinearMap.snd J (O m) (O d))) (a,0) :=(hasFDerivAt_fst (𝕜:=J)).sub (u1.comp (a,0) (hasFDerivAt_snd (𝕜:=J)))
    have p1:HasFDerivAt (fun p:O m×O d=>fun i:Fin d=>inner J (p.1-n p.2) (fderiv J n p.2 (b i))) (ContinuousLinearMap.pi fun i =>
       (innerSL J (c (b i))).comp (ContinuousLinearMap.fst J (O m) (O d)-c.comp (ContinuousLinearMap.snd J (O m) (O d))))
      (a,0):=by
     rw[hasFDerivAt_pi];intro i;have z0:DA J (fun p:O m×O d=>fderiv J n p.2 (b i)) (a,0) :=(((ContinuousLinearMap.apply J (O m) (b i)).contDiff.contDiffAt.comp _ ((R 0 (mem_ball_self P)).comp (a,0) contDiffAt_snd))).differentiableAt o;have qv:=z6.inner J z0.hasFDerivAt
     have z9 : (fderivInnerCLM J (a-n 0,fderiv J n 0 (b i))).comp ((ContinuousLinearMap.fst J (O m) (O d) -c.comp (ContinuousLinearMap.snd J (O m) (O d))).prod (fderiv J (fun p:O m×O d=>fderiv J n p.2 (b i)) (a,0))) =(innerSL J (c (b i))).comp (ContinuousLinearMap.fst J (O m) (O d) -
         c.comp (ContinuousLinearMap.snd J (O m) (O d))):=by
      apply ContinuousLinearMap.ext;intro v;simp only[clca,prod_apply,fderivInnerCLM_apply,qi,sS,inner_zero_left,zA,innerSL_apply_apply];exact real_inner_comm _ _
     exact z9 ▸ qv
    exact (hasFDerivAt_fst (𝕜:=J)).prodMk (eD.symm.hasFDerivAt.comp (a,0) p1)
   have t0:Function.Injective DH:=by
    rw[injective_iff_map_eq_zero];rintro⟨dx,du⟩ h0;have vb:dx=0:=ca Prod.fst h0;subst vb;have h2:eD.symm (fun i=>inner J (c (b i)) (-(c du)))=0:=(by have:=ca Prod.snd h0;simpa[DH] using this);have h3:∀i:Fin d,inner J (c (b i)) (c du)=0:=fun i=>(by have h4:=congr_fun (eD.symm.injective (by simpa using h2)) i;change -inner J (c (b i)) (c du)=0 at h4;exact neg_eq_zero.mp h4)
    have p0:du=∑i:Fin d,du i•b i:=by
     apply eD.injective;funext j;rw[mS,Finset.sum_apply]
     have qn:∀x:Fin d,eD (du.ofLp x•b x) j=if j=x then du.ofLp x else 0:=fun x=>by
      rw[ms,Pi.smul_apply,smul_eq_mul];change du.ofLp x*(PiLp.single (p:=2) (β:=fun _:Fin d=>J) x (1:J)).ofLp j=_;rw[PiLp.single_apply]
      split_ifs <;> ring
     simp_rw[qn];rw[Finset.sum_ite_eq univ j (fun x=>du.ofLp x),if_pos (mu j)];rfl
    have qf:inner J (c du) (c du)=0:=by
     calc inner J (c du) (c du)
         = inner J (c (∑i:Fin d,du i•b i)) (c du):=by rw[<-p0]
       _=∑i:Fin d,inner J (c (du i•b i)) (c du):=by rw[mS,sum_inner]
       _=0:=sum_eq_zero fun i _=>by rw[ms,real_inner_smul_left,h3 i,mZ]
    have qp:c du=0:=inner_self_eq_zero.mp qf;have qw:du=0:=qb (by rw[mz];exact qp);exact Prod.ext rfl qw
   have hh:Bijective DH.toLinearMap :=⟨t0,LinearMap.injective_iff_surjective.mp t0⟩
   let DHe:(O m×O d)≃L[J](O m×O d) :=
    (leB DH.toLinearMap hh).toContinuousLinearEquiv
   have r:HasFDerivAt H (DHe:(O m×O d)→L[J](O m×O d)) (a,0) :=y1;have t:CDA J (ord:WithTop ℕ∞) H (a,0) :=G a 0 (mem_ball_self P);let Q:=t.toOpenPartialHomeomorph H r o;have ho:(a,(0:O d))∈Q.source:=t.mem_toOpenPartialHomeomorph_source r o;have qj:H (a,0)=(a,0):=(by refine Prod.ext rfl ?_;have:(fun i:Fin d=>inner J (a-n 0) (fderiv J n 0 (b i)))=0:=(by funext i;rw[qi,sS,inner_zero_left];rfl);change eD.symm (fun i=>inner J (a-n 0) (fderiv J n 0 (b i)))=0;rw[this,mz]);have hl:(a,(0:O d))∈Q.target:=(by rw[<-qj];exact t.image_mem_toOpenPartialHomeomorph_target r o);have y0:CA (fderiv J H) (a,0):=(by have h1:CDO J 1 H (Set.univ×ˢball (0:O d) g):=fun p hp =>((G p.1 p.2 hp.2).of_le (by exact_mod_cast qu)).contDiffWithinAt;exact (h1.continuousOn_fderiv_of_isOpen (isOpen_univ.prod mob) le_rfl).continuousAt ((isOpen_univ.prod mob).mem_nhds ⟨smu _,mem_ball_self P⟩))
   have y9:∀ᶠ p in 𝓝 (a,(0:O d)),‖fderiv J H p-(DHe:(O m×O d)→L[J](O m×O d))‖ *
      ‖(DHe.symm:(O m×O d)→L[J](O m×O d))‖ < 1:=by
    have z1:CA (fun p =>
      ‖fderiv J H p-(DHe:(O m×O d)→L[J](O m×O d))‖ *‖(DHe.symm:(O m×O d)→L[J](O m×O d))‖) (a,0) :=
     ((y0.sub cA0).norm).mul cA0
    have ql:‖fderiv J H (a,0)-(DHe:(O m×O d)→L[J](O m×O d))‖ *
      ‖(DHe.symm:(O m×O d)→L[J](O m×O d))‖ < 1:=by
     rw[r.fderiv,sS,norm_zero,zM];exact one_pos
    exact z1.eventually (gt_mem_nhds ql)
   have i2:{p:O m×O d|p.2∈ball (0:O d) g}∈𝓝 (a,(0:O d)) :=continuousAt_snd.preimage_mem_nhds (ball_mem_nhds 0 P)
   have x9:{p:O m×O d |
     p∈Q.source/\p.2∈ball (0:O d) g/\
     ‖fderiv J H p-(DHe:(O m×O d)→L[J](O m×O d))‖ *‖(DHe.symm:(O m×O d)→L[J](O m×O d))‖ < 1}∈𝓝 (a,(0:O d)) :=
    inter_mem (Q.open_source.mem_nhds ho) (inter_mem i2 y9)
   obtain⟨u0,v0,T⟩:=Metric.mem_nhds_iff.mp x9;let l:J:=min u0 g;have q:0 < l:=lt_min v0 P;obtain⟨e,c0,y3⟩:=z3 l q (min_le_right _ _);have i0:CA (fun x:O m=>Q.symm (x,(0:O d))) a :=ContinuousAt.comp (f:=fun x:O m=>(x,(0:O d))) (Q.continuousAt_symm hl) (continuousAt_id.prodMk cA0);have qe:Q.symm (a,(0:O d))=(a,0):=(by have:=Q.left_inv ho;rwa[t.toOpenPartialHomeomorph_coe,qj] at this);have y8:{x:O m|(x,(0:O d))∈Q.target}∈𝓝 a :=(continuousAt_id.prodMk cA0).preimage_mem_nhds (Q.open_target.mem_nhds hl);have w0:{x:O m|Q.symm (x,(0:O d))∈ball (a,(0:O d)) l}∈𝓝 a :=i0.preimage_mem_nhds (by rw[qe];exact ball_mem_nhds _ q)
   have z2:{x:O m|(x,(0:O d))∈Q.target/\
     Q.symm (x,(0:O d))∈ball (a,(0:O d)) l}∈𝓝 a :=
    inter_mem y8 w0
   obtain⟨hj,h7,h6⟩:=Metric.mem_nhds_iff.mp z2;let δ:J:=min hj (min (e/2) (l/2));have V:0 < δ:=lt_min h7 (lt_min (half_pos c0) (half_pos q));let Z:O m->O m:=fun x=>n (Q.symm (x,(0:O d))).2;refine⟨δ,Z,V,?_,?_⟩
   ·
    intro x hx;have hx1:x∈ball a hj:=bsb (min_le_left _ _) hx;have ⟨hxtgt,hxsymm⟩:=h6 hx1;have W:=T (bsb (min_le_left _ _) hxsymm);obtain⟨Le,vd⟩:=v3 DHe (fderiv J H (Q.symm (x,0))) W.2.2;have r2:CDA J (ord:WithTop ℕ∞) H (Q.symm (x,0)) :=G _ _ W.2.1;have hg:HasFDerivAt H (Le:(O m×O d)→L[J](O m×O d)) (Q.symm (x,0)):=(by rw[vd];exact (r2.differentiableAt o).hasFDerivAt);have y6:CDA J (ord:WithTop ℕ∞) Q.symm (x,(0:O d)) :=Q.contDiffAt_symm hxtgt hg r2;have qm:CDA J (ord:WithTop ℕ∞) (fun z:O m=>(Q.symm (z,(0:O d))).2) x :=contDiffAt_snd.comp _ (y6.comp x (contDiffAt_id.prodMk contDiffAt_const));have y4:CDA J (ord:WithTop ℕ∞) n (Q.symm (x,(0:O d))).2 :=(k _ W.2.1).of_le (by exact_mod_cast Nat.le_succ ord);exact (y4.comp x qm).contDiffWithinAt
   ·
    intro x hx y qq h5
    have qy:dist x y < δ:=by
     calc dist x y=‖x-y‖:=dEq x y
       _<=‖x-a‖:=h5 a hk
       _=dist x a:=(dEq x a).symm
       _ < δ:=mmb.mp hx
    have qc:dist y a < e:=by
     have ve:2*δ<=e:=(by have h1:δ<=min (e/2) (l/2):=min_le_right _ _;have h2:min (e/2) (l/2)<=e/2:=min_le_left _ _;linarith)
     calc dist y a<=dist y x+dist x a:=dist_triangle _ _ _
       _=dist x y+dist x a:=by rw[dist_comm]
       _ < δ+δ:=add_lt_add qy (mmb.mp hx)
       _<=e:=by linarith
    obtain⟨u,r1,rfl⟩:=y3 ⟨qq,mmb.mpr qc⟩;have r0:u∈ball (0:O d) g:=bsb (min_le_right _ _) r1
    have qx:H (x,u)=(x,0):=by
     refine Prod.ext rfl ?_
     have h0:(fun i:Fin d=>inner J (x-n u) (fderiv J n u (b i)))=0:=by
      funext i;let hq:O d->O m:=fun v=>n (u+v);have qt:0 < g-dist u 0:=sub_pos.mpr (mmb.mp r0)
      have qa:∀v∈ball (0:O d) (g-dist u 0),hq v∈Y:=fun v hv =>
       qr (u+v) (by
        rw[mmb,dist_zero_right];have h1:‖v‖ < g-‖u‖:=(by simpa[mmb,dist_zero_right] using hv)
        calc ‖u+v‖<=‖u‖+‖v‖:=nAl u v
          _ < g:=by linarith)
      have p2:HasFDerivAt hq (fderiv J n u) 0:=(by have h1:HasFDerivAt n (fderiv J n u) (u+0):=(by rw[az];exact ((k u r0).differentiableAt (by exact_mod_cast Nat.succ_ne_zero ord)).hasFDerivAt);have h2:HasFDerivAt (fun v:O d=>u+v) (ContinuousLinearMap.id J (O d)) 0 :=(hasFDerivAt_id (0:O d)).const_add u;have hc:=h1.comp (0:O d) h2;rw[ContinuousLinearMap.comp_id] at hc;exact hc);have qo:=v4 h5 qt (by simp[hq]) qa p2.differentiableAt (b i);rwa[p2.fderiv] at qo
     change eD.symm (fun i=>inner J (x-n u) (fderiv J n u (b i)))=0;rw[h0,mz]
    have z5:(x,u)∈Q.source:=(by have qd:dist x a < l:=(by have h1:δ<=min (e/2) (l/2):=min_le_right _ _;have h2:min (e/2) (l/2)<=l/2:=min_le_right _ _;have h3:dist x a < δ:=mmb.mp hx;linarith);have y5:(x,u)∈ball (a,(0:O d)) l:=(by rw[mmb,Prod.dist_eq];exact max_lt qd (mmb.mp r1));exact (T (bsb (min_le_left _ _) y5)).1);have qg:(x,u)=Q.symm (x,0):=(by have h1:=Q.left_inv z5;rw[t.toOpenPartialHomeomorph_coe,qx] at h1;exact h1.symm);dsimp only[Z];rw[<-qg]
  let f2:∀a:Y,J:=fun a=>cc (s a.1 a.2);let U:∀a:Y,O m->O m:=fun a=>cc (ccs (s a.1 a.2));have V:∀a:Y,0 < f2 a:=fun a=>(ccs (ccs (s a.1 a.2))).1;have y7:∀a:Y,CDO J (ord:WithTop ℕ∞) (U a) (ball a.1 (f2 a)) :=fun a=>(ccs (ccs (s a.1 a.2))).2.1;have i1:∀ (a:Y) (x:O m),x∈ball a.1 (f2 a)->∀y∈Y,(∀z∈Y,‖x-y‖<=‖x-z‖)->y=U a x :=fun a=>(ccs (ccs (s a.1 a.2))).2.2;let f0:Set (O m):=⋃a:Y,ball a.1 (f2 a);have hf:iO f0:=isOpen_iUnion fun _=>mob;have vc:Y⊆f0:=fun y hy=>miU.mpr ⟨⟨y,hy⟩,mem_ball_self (V ⟨y,hy⟩)⟩;have X:∀x:O m,∃y∈Y,∀z∈Y,‖x-y‖<=‖x-z‖:=fun x=>(by obtain⟨y,qq,h5⟩:=hd.exists_isMinOn hr ((cc0.sub cid).norm.continuousOn);exact⟨y,qq,fun z hz=>h5 hz⟩);let w:O m->O m:=fun x=>cc (X x);have f1:∀x,w x∈Y:=fun x=>(ccs (X x)).1;have F:∀x,∀z∈Y,‖x-w x‖<=‖x-z‖:=fun x=>(ccs (X x)).2;have z7:∀y∈Y,w y=y:=fun y hy=>(by have h0:‖y-w y‖<=0:=(by simpa using F y y hy);have h1:y-w y=0:=norm_eq_zero.mp (lA h0 (nn _));exact (sub_eq_zero.mp h1).symm);have z8:CDO J (ord:WithTop ℕ∞) w f0:=(by intro x hx;rcases miU.mp hx with ⟨a,y2⟩;have va:w =ᶠ[𝓝 x] U a :=eEm (isOpen_ball.mem_nhds y2) fun z hz =>i1 a z hz (w z) (f1 z) (F z);exact (((y7 a).contDiffAt (isOpen_ball.mem_nhds y2)).congr_of_eventuallyEq va).contDiffWithinAt);exact⟨f0,w,hf,vc,z8,fun x _=>f1 x,z7,fun x _=>F x⟩
 . refine⟨∅,id,isOpen_empty,fun y hy=>(hr ⟨y,hy⟩).elim,contDiffOn_empty,fun _ h=>h.elim,fun y hy=>(hr ⟨y,hy⟩).elim,fun _ h=>h.elim⟩
lemma v6 {m d:ℕ}{Y o:Set (O m)}(n:ICp Y)(G:iO o)(z3:Y⊆o)(k:O m->O m)(l:ContinuousOn k o)(v:∀x∈o,k x∈Y)(h6:∀y∈Y,k y=y)(i2:∀x∈o,∀y∈Y,‖x-k x‖<=‖x-y‖)(V:O m->O m)(F:ContinuousOn V Y)(y0:∀y∈Y,V y≠0)(r0:∀y∈Y,∃ (r:J) (γ:O d->O m) (w:O d),0 < r/\γ 0=y/\(∀u∈ball (0:O d) r,γ u∈Y)/\DA J γ 0/\fderiv J γ 0 w=V y) : (∀i,MF Q0 ((SC Y).H i))/\(∀i,m < i->SS ((SC Y).H i))/\
  ∑i∈frg (m+1),(-1:ℤ)^i*(finrank Q0 ((SC Y).H i):ℤ)=0:=by
 let b:O m≃L[J](Fin m->J):=eE (Fin m) J;let Y':Set (Fin m->J):=b '' Y;let U':Set (Fin m->J):=b '' o;have U:ICp Y':=n.image b.continuous;have X:iO U':=b.toHomeomorph.isOpenMap _ G;have u0:Y'⊆U':=image_mono z3
 have a:Y≃ₜY' :=
  { toFun:=fun y=>⟨b y.1,⟨y.1,y.2,rfl⟩⟩
    invFun:=fun j=>⟨b.symm j.1,by rcases j.2 with ⟨y,P,y3⟩;rw[<-y3,b.symm_apply_apply];exact P⟩
    left_inv:=fun y=>se (b.symm_apply_apply y.1)
    right_inv:=fun j=>se (b.apply_symm_apply j.1)
    continuous_toFun:=(b.continuous.comp csv).subtype_mk _
    continuous_invFun:=(b.symm.continuous.comp csv).subtype_mk (fun j=>by rcases j.2 with ⟨y,P,y3⟩;change b.symm j.1∈Y;rw[<-y3,b.symm_apply_apply];exact P) }
 have R:∃c:J,0 < c/\∀y∈Y,∀s∈Icc (0:J) 1,y+(s*c)•V y∈o:=by
  by_cases i0:Y.Nonempty
  . have y1:∃Mv:J,0 < Mv/\∀y∈Y,‖V y‖<=Mv:=by
     obtain⟨ym,_,z6⟩:=n.exists_isMaxOn i0 (continuous_norm.comp_continuousOn F)
     exact⟨‖V ym‖+1,by positivity,fun y P=>by
      have h1:‖V y‖<=‖V ym‖:=z6 P;linarith⟩
    obtain⟨Mv,h3,r1⟩:=y1;have g:∀y∈Y,∃y7 > 0,ball y (2*y7)⊆o:=fun y P=>(by obtain⟨ε,z4,ha⟩:=mOi.mp G y (z3 P);exact⟨ε/2,half_pos z4,by rwa[mul_div_cancel₀ _ two_ne_zero]⟩);obtain⟨t0,h4⟩:=n.elim_finite_subcover (fun y:Y=>ball y.1 (cc (g y.1 y.2))) (fun _=>mob) (fun y P=>miU.mpr ⟨⟨y,P⟩,mem_ball_self (ccs (g y P)).1⟩);obtain⟨z9,u1⟩:=i0;have h5:t0.Nonempty:=(by rcases miU2.mp (h4 u1) with ⟨q,y5,_⟩;exact⟨q,y5⟩);let ρ:J:=t0.inf' h5 (fun q=>cc (g q.1 q.2));have y6:0 < ρ:=(lt_inf'_iff h5).mpr fun q _=>(ccs (g q.1 q.2)).1;refine⟨ρ/(2*Mv),by positivity,fun y P s hs=>?_⟩;rcases miU2.mp (h4 P) with ⟨q,y5,z5⟩;have hb:=inf'_le (f:=fun q:Y=>cc (g q.1 q.2)) y5;apply (ccs (g q.1 q.2)).2;rw[mmb];have v0:dist (y+(s*(ρ/(2*Mv)))•V y) y < ρ:=(by rw[dEq,aSc,nSm,rNn (by have:=hs.1;positivity)];have h1:s*(ρ/(2*Mv))*‖V y‖<=1*(ρ/(2*Mv))*Mv :=mul_le_mul (mlr hs.2 (by positivity)) (r1 y P) (nn _) (by positivity);have h2:1*(ρ/(2*Mv))*Mv=ρ/2:=(by field_simp[h3.ne']);linarith)
    calc dist (y+(s*(ρ/(2*Mv)))•V y) q.1
        ≤ dist (y+(s*(ρ/(2*Mv)))•V y) y+dist y q.1:=dist_triangle _ _ _
      _ < ρ+cc (g q.1 q.2):=add_lt_add v0 z5
      _<=2*cc (g q.1 q.2):=by linarith
  . exact⟨1,one_pos,fun y P=>(i0 ⟨y,P⟩).elim⟩
 obtain⟨c,Q,e⟩:=R
 let r':C(U',Y') :=
  ⟨fun x'=>⟨b (k (b.symm x'.1)),⟨k (b.symm x'.1),v _ (by rcases x'.2 with ⟨x,hx,y4⟩;rw[<-y4,b.symm_apply_apply];exact hx),rfl⟩⟩,(b.continuous.comp (l.comp_continuous (b.symm.continuous.comp csv) (fun x'=>by rcases x'.2 with ⟨x,hx,y4⟩;change b.symm x'.1∈o;rw[<-y4,b.symm_apply_apply];exact hx))).subtype_mk _⟩
 have f0:∀j:Y',r' ⟨j.1,u0 j.2⟩=j:=fun j=>(by rcases j with ⟨_,⟨y,P,rfl⟩⟩;apply se;change b (k (b.symm (b y)))=b y;rw[b.symm_apply_apply,h6 y P]);have t:Continuous (fun y:Y=>V y.1) :=F.comp_continuous csv fun y=>y.2;have f1:Continuous (fun y:Y=>k (y.1+c•V y.1)) :=l.comp_continuous (csv.add (t.const_smul c)) (fun y=>by simpa using e y.1 y.2 1 ⟨zero_le_one,le_rfl⟩)
 let f:C(Y,Y) :=
  ⟨fun y=>⟨k (y.1+c•V y.1),v _ (by simpa using e y.1 y.2 1 ⟨zero_le_one,le_rfl⟩)⟩,f1.subtype_mk _⟩
 have p2:∀y:Y,f y≠y:=fun y z8=>by
  have z1:k (y.1+c•V y.1)=y.1:=ca val z8;have z7:y.1+c•V y.1∈o:=(by simpa using e y.1 y.2 1 ⟨zero_le_one,le_rfl⟩);obtain⟨r,γ,w,i1,z0,y9,c0,y8⟩:=r0 y.1 y.2
  have z2:∀z∈Y,‖(y.1+c•V y.1)-y.1‖<=‖(y.1+c•V y.1)-z‖ :=
   fun z hz=>by have:=i2 _ z7 z hz;rwa[z1] at this
  have h7:=v4 z2 i1 z0 y9 c0 w;rw[aSc,y8,real_inner_smul_left,real_inner_self_eq_norm_sq] at h7;have p0:‖V y.1‖^2=0:=(mul_eq_zero.mp h7).resolve_left Q.ne';exact y0 y.1 y.2 (norm_eq_zero.mp (sq_eq_zero_iff.mp p0))
 let f':C(Y',Y') :=
  (⟨a,a.continuous⟩:C(Y,Y')).comp (f.comp ⟨a.symm,a.symm.continuous⟩)
 have f2:∀j:Y',f' j≠j:=fun j h =>p2 (a.symm j) (a.injective (by simpa[f'] using h))
 have T:Ne0 (Ht0 f' (cI Y')):=by
  let H:C(uI×Y,Y) :=
   ⟨fun p=>⟨k (p.2.1+((1-p.1.1)*c)•V p.2.1),v _ (e p.2.1 p.2.2 (1-p.1.1) ⟨by linarith [p.1.2.2],by linarith [p.1.2.1]⟩)⟩,(l.comp_continuous ((cc1 cf2).add (((cc0.sub (cc1 cf1)).mul cc0).smul (t.comp cf2))) (fun p=>e p.2.1 p.2.2 (1-p.1.1) ⟨by linarith [p.1.2.2],by linarith [p.1.2.1]⟩)).subtype_mk _⟩
  refine ⟨{
   toFun:=fun p=>a (H (p.1,a.symm p.2))
   continuous_toFun:=a.continuous.comp (H.continuous.comp (cf1.prodMk (a.symm.continuous.comp cf2)))
   map_zero_left:=fun j=>by
    have h0:H (0,a.symm j)=f (a.symm j):=(by apply se;change k ((a.symm j).1+((1-(0:J))*c)•V (a.symm j).1) =k ((a.symm j).1+c•V (a.symm j).1);rw[sZ,oM]);change a (H (0,a.symm j))=a (f (a.symm j));rw[h0]
   map_one_left:=fun j=>by
    have h1:H (1,a.symm j)=a.symm j:=(by apply se;change k ((a.symm j).1+((1-(1:J))*c)•V (a.symm j).1)=_;simp[h6 _ (a.symm j).2]);rw[h1];exact a.apply_symm_apply j }⟩
 obtain⟨y2,x9,r2⟩:=s7 U X u0 r' f0 f' f2 T;obtain⟨p1,Z,W⟩:=u9 (v1 a);refine⟨fun i=>(Z i).mpr (y2 i),fun i hi=>(W i).mpr (x9 i hi),?_⟩;have hQ:(∑i∈frg (m+1),(-1:Q0)^i*(finrank Q0 ((SC Y).H i):Q0))=0:=(by simp_rw[p1];exact r2);have w0:((∑i∈frg (m+1),(-1:ℤ)^i*(finrank Q0 ((SC Y).H i):ℤ):ℤ):Q0)=0:=(by push_cast;exact hQ);exact_mod_cast w0
structure GC (n:ℕ) (M:Type) [TS M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M] where
 S:AffineSubspace J (O n)
 hk:0 < finrank J S.direction
 hkn:finrank J S.direction < n
 haff:InvAff n M S
 f:O n
 hx1:f∈S
 N:ℕ
 j:M->O N
 g:M->M->O n
 v:M->O N
 w:M->J
 u:M->J
 z:J
 k:0 < z
 b:Topology.IsClosedEmbedding j
 p:Continuous v
 o:Continuous w
 c:Continuous u
 q:∀p,0<=w p
 s:∀p,w p=0<->chM n p p∈S
 t:∀p,v p=0<->chM n p p∈S
 r:∃p,0 < w p
 l:∀p,w p<=2*z->w p<=u p
 a:∀q:M,CDO J 3 (j∘cMs n q) (chM n q).target/\CDO J 3 (w∘cMs n q) (chM n q).target/\CDO J 3 (fun x=>g q (cMs n q x)) (chM n q).target/\(∀p∈(chM n q).source,Function.Injective (fderiv J (j∘cMs n q) (chM n q p))/\v p=fderiv J (j∘cMs n q) (chM n q p) (g q p)/\u p=fderiv J (w∘cMs n q) (chM n q p) (g q p)/\(S.directionᗮ.subtypeL.comp S.directionᗮ.orthogonalProjection) (g q p) =(S.directionᗮ.subtypeL.comp S.directionᗮ.orthogonalProjection) (chM n q p-f))
 y:∀p₀:M,chM n p₀ p₀∈S->
  let Pp:O n→L[J]O n:=S.directionᗮ.subtypeL.comp S.directionᗮ.orthogonalProjection
  ∃C c₁ c₂ r:J,0 < C/\0 < c₁/\0 < c₂/\0 < r/\ball (chM n p₀ p₀) r⊆(chM n p₀).target/\(∀x∈ball (chM n p₀ p₀) r,c₁*‖Pp (x-f)‖^2<=w (cMs n p₀ x)/\w (cMs n p₀ x)<=c₂*‖Pp (x-f)‖^2)/\(∀x∈ball (chM n p₀ p₀) r,∀y∈ball (chM n p₀ p₀) r,∀t∈Icc (0:J) 1,w (cMs n p₀ y) ≤ t^2*w (cMs n p₀ x) +C*(‖y-x‖*‖Pp (y-f)‖^2 +‖Pp (y-f)-t•Pp (x-f)‖ *(‖Pp (y-f)‖+t*‖Pp (x-f)‖)))
section WithCtx
variable {n:ℕ} {M:Type} [TS M] [T2Space M]
 [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M]
structure RM (ctx:GC n M) where
 U_M:Set (O ctx.N)
 r_M:O ctx.N->O ctx.N
 projM:O ctx.N->M
 hU_open:iO U_M
 hYU:sRg ctx.j⊆U_M
 hr_cd:CDO J 2 r_M U_M
 hr_mem:∀x∈U_M,r_M x∈sRg ctx.j
 hr_id:∀y∈sRg ctx.j,r_M y=y
 hr_min:∀x∈U_M,∀y∈sRg ctx.j,‖x-r_M x‖<=‖x-y‖
 hproj_cont:ContinuousOn projM U_M
 hproj_ι:∀p:M,projM (ctx.j p)=p
 hι_proj:∀x∈U_M,ctx.j (projM x)=r_M x
 hchart_proj:∀q:M,∃W_q:Set (O ctx.N),iO W_q/\ctx.j q∈W_q/\W_q⊆U_M/\(∀x∈W_q,projM x∈(chM n q).source)/\CDO J 2 (chM n q∘projM) W_q
 hρ_proj_cd:CDO J 2 (ctx.w∘projM) U_M
 hρ_proj_fd:∀p:M,fderiv J (ctx.w∘projM) (ctx.j p) (ctx.v p)=ctx.u p
lemma v7 (a:GC n M):Ne0 (RM a):=by
 let z8:Set (O a.N):=sRg a.j;have v0:ICp z8:=isCompact_range a.b.continuous
 have u0:∀y0∈z8,∃ (l:J) (γ:O n->O a.N) (W₀:Set (O a.N)),0 < l/\iO W₀/\y0∈W₀/\γ 0=y0/\CDO J ((2+1:ℕ):WithTop ℕ∞) γ (ball (0:O n) l)/\Function.Injective (fderiv J γ 0)/\(∀u∈ball (0:O n) l,γ u∈z8)/\
    (∀f0:J,0 < f0->f0<=l->∃δ > 0,z8∩ball y0 δ⊆γ '' ball (0:O n) f0):=by
  rintro _ ⟨h,rfl⟩;let d:=chM n h;let xc:=d h;have G:=mcs (O n) h;have hxc:=d.map_source G;obtain⟨l,hb,f1⟩:=mOi.mp d.open_target xc hxc;let γ:O n->O a.N:=fun u=>a.j (d.symm (xc+u));have ho:γ 0=a.j h:=(by simp[γ,xc,d.left_inv G]);have y3:CDO J ((2+1:ℕ):WithTop ℕ∞) γ (ball (0:O n) l):=(by have hr:CDO J 3 (fun u:O n=>xc+u) (ball (0:O n) l) :=contDiffOn_const.add contDiffOn_id;have hd:Set.MapsTo (fun u:O n=>xc+u) (ball (0:O n) l) d.target:=fun u hu =>f1 (by simpa[mmb,dEq] using hu);exact (a.a h).1.comp hr hd);have p2:Function.Injective (fderiv J γ 0):=(by have h1:HasFDerivAt (a.j∘d.symm) (fderiv J (a.j∘d.symm) xc) (xc+0):=(by rw[az];exact ((a.a h).1.contDiffAt (d.open_target.mem_nhds hxc)).differentiableAt (by simp) |>.hasFDerivAt);have h2:HasFDerivAt (fun u:O n=>xc+u) (ContinuousLinearMap.id J (O n)) 0 :=(hasFDerivAt_id (0:O n)).const_add xc;have hc:=h1.comp (0:O n) h2;rw[ContinuousLinearMap.comp_id] at hc;have qg:fderiv J γ 0=fderiv J (a.j∘d.symm) xc:=hc.fderiv;rw[qg];exact ((a.a h).2.2.2 h G).1);refine⟨l,γ,Set.univ,hb,isOpen_univ,smu _,ho,y3,p2,fun u _=>⟨d.symm (xc+u),rfl⟩,fun f0 ha hh=>?_⟩;let Vopen:Set M:=d.source∩d⁻¹' ball xc f0;have z4:iO Vopen:=d.continuousOn.isOpen_inter_preimage d.open_source mob;obtain⟨Uopen,z6,z9⟩:=a.b.isEmbedding.isOpen_iff.mp z4;have t0:a.j h∈Uopen:=(by have:h∈Vopen:=⟨G,mem_ball_self ha⟩;rw[<-z9] at this;exact this);obtain⟨δ,qa,p1⟩:=mOi.mp z6 (a.j h) t0;refine⟨δ,qa,fun y ⟨qe,qd⟩=>?_⟩;rcases qe with ⟨p,rfl⟩;have hy:p∈Vopen:=(by rw[<-z9];exact p1 qd);refine⟨d p-xc,?_,?_⟩
  . rw[mmb,dist_zero_right];simpa[mmb,dEq] using hy.2
  . simp only[γ,add_sub_cancel,d.left_inv hy.1]
 obtain⟨w,f,e,hg,r,U,V,y7⟩ :=v5 (ord:=2) (by omega) v0 u0;let b:O a.N->M:=fun x=>Function.invFun a.j (f x);have o:∀p:M,b (a.j p)=p:=fun p=>(by dsimp only[b];rw[V _ ⟨p,rfl⟩,leftInverse_invFun a.b.injective p]);have i:∀x∈w,a.j (b x)=f x:=fun x R=>(by rcases U x R with ⟨p,hp⟩;dsimp only[b];rw[<-hp,leftInverse_invFun a.b.injective p]);have s:ContinuousOn b w:=(by rw[a.b.isEmbedding.continuousOn_iff];exact r.continuousOn.congr (fun x R=>i x R))
 have k:∀q:M,∃h6:Set (O a.N),iO h6/\a.j q∈h6/\h6⊆w/\(∀x∈h6,b x∈(chM n q).source)/\
   CDO J 2 (chM n q∘b) h6:=by
  intro q;let d:=chM n q;let xq:=d q;have z7:=mcs (O n) q;have hv:=d.map_source z7;let i0:O n→L[J]O a.N:=fderiv J (a.j∘d.symm) xq;have h4:Function.Injective i0:=((a.a q).2.2.2 q z7).1;obtain⟨hf,x9⟩:=i0.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h4);let c:O a.N→L[J]O n:=hf.toContinuousLinearMap;let F:O n->O n:=fun u=>c (a.j (d.symm u));have X:CDA J 3 F xq :=c.contDiff.contDiffAt.comp _ ((a.a q).1.contDiffAt (d.open_target.mem_nhds hv));have W:HasFDerivAt F (ContinuousLinearMap.id J (O n)) xq:=(by have h1:HasFDerivAt (a.j∘d.symm) i0 xq :=(((a.a q).1.contDiffAt (d.open_target.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt;have h2:=c.hasFDerivAt.comp xq h1;have hq:c.comp i0=ContinuousLinearMap.id J (O n):=(by apply ContinuousLinearMap.ext;intro v;exact lcf x9 v);rwa[hq] at h2);let eF:=X.toOpenPartialHomeomorph F (f':=ContinuousLinearEquiv.refl J (O n)) W (by simp);have r0:xq∈eF.source :=X.mem_toOpenPartialHomeomorph_source (f':=ContinuousLinearEquiv.refl J (O n)) W (by simp);have hj:F xq∈eF.target :=X.image_mem_toOpenPartialHomeomorph_target (f':=ContinuousLinearEquiv.refl J (O n)) W (by simp);have T:CDA J 3 eF.symm (F xq) :=X.to_localInverse (f':=ContinuousLinearEquiv.refl J (O n)) W (by simp);obtain⟨qk,r1,y5⟩:=T.contDiffOn (m:=2) (by norm_num) (by simp);obtain⟨y2,w0,p0,hl⟩:=mem_nhds_iff.mp r1;have z5:CDO J 2 eF.symm y2:=y5.mono w0
  let t:Set (O a.N) :=
   w∩b⁻¹' (d.source∩d⁻¹' eF.source)∩(fun x=>c (f x))⁻¹' y2
  have Z:iO t:=(by have y8:iO (d.source∩d⁻¹' eF.source) :=d.continuousOn.isOpen_inter_preimage d.open_source eF.open_source;have z0:iO (w∩b⁻¹' (d.source∩d⁻¹' eF.source)) :=s.isOpen_inter_preimage e y8;have y9:iO (w∩(fun x=>c (f x))⁻¹' y2) :=(c.continuous.comp_continuousOn r.continuousOn).isOpen_inter_preimage e p0;have qi:t=(w∩b⁻¹' (d.source∩d⁻¹' eF.source))∩(w∩(fun x=>c (f x))⁻¹' y2):=(by ext x;simp[t];tauto);rw[qi];exact z0.inter y9)
  have r2:a.j q∈t:=by
   refine⟨⟨hg ⟨q,rfl⟩,?_⟩,?_⟩
   . rw[Set.mem_preimage,o q];exact⟨z7,r0⟩
   . rw[Set.mem_preimage,V _ ⟨q,rfl⟩];change c (a.j q)∈y2;have:c (a.j q)=F xq:=(by dsimp only[F,xq];rw[d.left_inv z7]);rwa[this]
  refine⟨t,Z,r2,fun x R=>R.1.1,fun x R=>R.1.2.1,?_⟩;have z2:Set.EqOn (d∘b) (fun x=>eF.symm (c (f x))) t:=(by intro x R;have y6:d (b x)∈eF.source:=R.1.2.2;have qj:F (d (b x))=c (f x):=(by dsimp only[F];rw[d.left_inv R.1.2.1,i x R.1.1]);change d (b x)=eF.symm (c (f x));rw[<-qj];exact (eF.left_inv y6).symm);have u1:CDO J 2 (fun x=>eF.symm (c (f x))) t :=z5.comp (c.contDiff.comp_contDiffOn (r.mono fun x R=>R.1.1)) (fun x R=>R.2);exact u1.congr z2
 have j:CDO J 2 (a.w∘b) w:=by
  intro x R;let q:=b x;let d:=chM n q;obtain⟨h6,Q,h5,hk,c0,z3⟩:=k q;have y1:f x=a.j q:=(i x R).symm;have y4:w∩f⁻¹' h6∈𝓝 x :=inter_mem (e.mem_nhds R) ((r.continuousOn.continuousAt (e.mem_nhds R)).preimage_mem_nhds (y1 ▸ Q.mem_nhds h5));have i2:CDA J 2 (fun z=>(a.w∘d.symm) ((d∘b) (f z))) x:=(by have h1:CDA J 2 f x:=r.contDiffAt (e.mem_nhds R);have h2:CDA J 2 (d∘b) (f x) :=z3.contDiffAt (y1 ▸ Q.mem_nhds h5);have h3:CDA J 2 (a.w∘d.symm) ((d∘b) (f x)):=(by have z1:(d∘b) (f x)∈d.target:=d.map_source (c0 (f x) (y1 ▸ h5));exact ((a.a q).2.1.contDiffAt (d.open_target.mem_nhds z1)).of_le (by norm_num));exact ContDiffAt.comp (g:=a.w∘d.symm) x h3 (h2.comp x h1))
  have qh:(a.w∘b) =ᶠ[𝓝 x] (fun z=>(a.w∘d.symm) ((d∘b) (f z))):=by
   filter_upwards [y4] with z ⟨qc,qb⟩
   have qf:b (f z)=b z:=(by dsimp only[b];rw[V _ (U z qc)]);change a.w (b z)=a.w (d.symm (d (b (f z))));rw[d.left_inv (c0 (f z) qb),qf]
  exact (i2.congr_of_eventuallyEq qh).contDiffWithinAt
 refine⟨⟨w,f,b,e,hg,r,U,V,y7,s,o,i,k,j,fun p=>?_⟩⟩;let d:=chM n p;let xp:=d p;have G:=mcs (O n) p;have hw:=d.map_source G;have f2:DA J (a.w∘b) (a.j p) :=(j.contDiffAt (e.mem_nhds (hg ⟨p,rfl⟩))).differentiableAt (by simp);have h0:DA J (a.j∘d.symm) xp :=((a.a p).1.contDiffAt (d.open_target.mem_nhds hw)).differentiableAt (by simp)
 have i1:((a.w∘b)∘(a.j∘d.symm)) =ᶠ[𝓝 xp] (a.w∘d.symm):=by
  filter_upwards [d.open_target.mem_nhds hw] with y _
  change a.w (b (a.j (d.symm y)))=a.w (d.symm y);rw[o]
 have Y:DA J (a.w∘b) ((a.j∘d.symm) xp):=(by change DA J (a.w∘b) (a.j (d.symm (d p)));rw[d.left_inv G];exact f2);have P:=fderiv_comp xp Y h0;rw[i1.fderiv_eq] at P;have h7:=DFunLike.congr_fun P (a.g p p);simp only[clca] at h7;change fderiv J (a.w∘d.symm) (d p) (a.g p p) =fderiv J (a.w∘b) (a.j (d.symm (d p))) (fderiv J (a.j∘d.symm) (d p) (a.g p p)) at h7;rw[d.left_inv G,← ((a.a p).2.2.2 p G).2.1,← ((a.a p).2.2.2 p G).2.2.1] at h7;exact h7.symm
lemma v8 (a:GC n M)(q:∀p:M,chM n p p∉a.S) :
  eulerCharacteristic n M=0:=by
 obtain⟨⟨h0,c0,F,j,Z,P,l,L,k,c,b,_,_,_,_⟩⟩:=v7 a;let d:Set (O a.N):=sRg a.j;have g:ICp d:=isCompact_range a.b.continuous;let V:O a.N->O a.N:=fun x=>a.v (F x);have h:ContinuousOn V d :=a.p.comp_continuousOn (c.mono Z);have R:∀y∈d,V y≠0:=(by rintro _ ⟨p,rfl⟩;dsimp only[V];rw[b p];exact mt (a.t p).mp (q p))
 have s:∀y∈d,∃ (r:J) (v:O n->O a.N) (w:O n),0 < r/\v 0=y/\(∀u∈ball (0:O n) r,v u∈d)/\
   DA J v 0/\fderiv J v 0 w=V y:=by
  rintro _ ⟨p,rfl⟩;let t:=chM n p;let z:=t p;have U:=mcs (O n) p;have Y:=t.map_source U;obtain⟨r,hr,_⟩:=mOi.mp t.open_target z Y;let v:O n->O a.N:=fun u=>a.j (t.symm (z+u));have h1:HasFDerivAt (a.j∘t.symm) (fderiv J (a.j∘t.symm) z) (z+0):=(by rw[az];exact (((a.a p).1.contDiffAt (t.open_target.mem_nhds Y)).differentiableAt (by simp)).hasFDerivAt);have h2:HasFDerivAt (fun u:O n=>z+u) (ContinuousLinearMap.id J (O n)) 0 :=(hasFDerivAt_id (0:O n)).const_add z;have hc:=h1.comp (0:O n) h2;rw[ContinuousLinearMap.comp_id] at hc;refine⟨r,v,a.g p p,hr,by simp[v,z,t.left_inv U],fun u _=>⟨_,rfl⟩,hc.differentiableAt,?_⟩;have f2:fderiv J v 0=fderiv J (a.j∘t.symm) z:=hc.fderiv;rw[f2];dsimp only[V];rw[b p];exact ((a.a p).2.2.2 p U).2.1.symm
 obtain⟨_,Q,T⟩:=v6 g j Z c0 P.continuousOn
  l L k V h R s
 let f:M≃ₜd:=a.b.toHomeomorph;obtain⟨o,_,W⟩:=u9 (v1 f);have f0:1<=n:=(by have:=a.hk;have:=a.hkn;omega);have G:∀i,n < i->SS ((SC M).H i) :=s8 f0 M;let D:ℕ:=max n a.N;rw[u8 (D:=D) (le_max_left n a.N) G]
 have e:∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC M).H i):ℤ) =
   ∑i∈frg (a.N+1),(-1:ℤ)^i*(finrank Q0 ((SC d).H i):ℤ):=by
  simp_rw[o];symm;refine sum_subset (range_mono (Nat.succ_le_succ (le_max_right n a.N))) fun i hi X=>?_;have f1:a.N < i:=(by rw[mRg] at hi X;omega)
  haveI:SS ((SC d).H i):=Q i f1
  rw[fZs];simp
 rw[e,T]
lemma v9 (a:GC n M) :
  let Zset:Set M:={p:M|chM n p p∈a.S};let h:Set (O a.N):=a.j '' Zset
  ∃ (t:Set (O a.N)) (s:O a.N->O a.N),iO t/\h⊆t/\CDO J 2 s t/\(∀x∈t,s x∈h)/\(∀y∈h,s y=y)/\(∀x∈t,∀y∈h,‖x-s x‖<=‖x-y‖)/\
   (∀i,MF Q0 ((SC Zset).H i)):=by
 intro Zset h;let k:=finrank J a.S.direction;have l:IsClosed Zset:=t5 a.S a.haff;have i0:ICp Zset:=l.isCompact;have o:ICp h:=i0.image a.b.continuous;let z1:finrank J (O k)=finrank J a.S.direction:=(by simp[O,k]);let y5:O k ≃ₗ[J] a.S.direction:=ofFinrankEq (O k) a.S.direction z1;let c:O k≃L[J]a.S.direction:=y5.toContinuousLinearEquiv
 have U:∀h0∈h,∃ (d:J) (W:O k->O a.N) (W₀:Set (O a.N)),0 < d/\iO W₀/\h0∈W₀/\W 0=h0/\CDO J ((2+1:ℕ):WithTop ℕ∞) W (ball (0:O k) d)/\Function.Injective (fderiv J W 0)/\(∀u∈ball (0:O k) d,W u∈h)/\
    (∀G:J,0 < G->G<=d->∃δ > 0,h∩ball h0 δ⊆W '' ball (0:O k) G):=by
  rintro _ ⟨e,R,rfl⟩;let f:=chM n e;let j:=f e;have p1:=mcs (O n) e;have hxc:=f.map_source p1;obtain⟨v0,y2,T⟩:=mOi.mp f.open_target j hxc;let V:J:=‖(c:O k→L[J]a.S.direction)‖+1;have F:0 < V:=(by positivity);let d:J:=v0/V;have r2:0 < d:=div_pos y2 F;let incl:O k→L[J]O n:=a.S.direction.subtypeL.comp c.toContinuousLinearMap;let W:O k->O a.N:=fun u=>a.j (f.symm (j+incl u));have f2:Set.MapsTo (fun u:O k=>j+incl u) (ball (0:O k) d) f.target:=fun u hu=>(by apply T;rw[mmb,dEq,aSc];have h1:‖incl u‖<=‖(c:O k→L[J]a.S.direction)‖*‖u‖ :=lOn (c:O k→L[J]a.S.direction) u;have y9:‖u‖ < v0/V:=(by simpa[mmb,dist_zero_right,d] using hu);have h2:‖(c:O k→L[J]a.S.direction)‖*‖u‖<=V*‖u‖ :=mlr (by dsimp only[V];linarith) (nn u);have h3:V*‖u‖ < v0:=(lt_div_iff₀' F).mp y9;linarith);have h6:CDO J ((2+1:ℕ):WithTop ℕ∞) W (ball (0:O k) d) :=(a.a e).1.comp (contDiffOn_const.add incl.contDiff.contDiffOn) f2;have Y:Function.Injective (fderiv J W 0):=(by have h1:HasFDerivAt (a.j∘f.symm) (fderiv J (a.j∘f.symm) j) (j+incl 0):=(by rw[mz,az];exact (((a.a e).1.contDiffAt (f.open_target.mem_nhds hxc)).differentiableAt (by simp)).hasFDerivAt);have h2:HasFDerivAt (fun u:O k=>j+incl u) incl 0 :=(incl.hasFDerivAt (x:=0)).const_add j;have hc:=h1.comp (0:O k) h2;have z2:fderiv J W 0=(fderiv J (a.j∘f.symm) j).comp incl:=hc.fderiv;rw[z2];exact ((a.a e).2.2.2 e p1).1.comp (Subtype.val_injective.comp c.injective));have y0:∀u∈ball (0:O k) d,W u∈h:=fun u hu=>(by have ht:=f2 hu;refine⟨f.symm (j+incl u),?_,rfl⟩;have y1:f.symm (j+incl u)∈f.source:=f.map_target ht;apply (t4 a.S a.haff y1).mp;rw[f.right_inv ht];have y3:(c u:O n) +ᵥ j∈a.S :=vAm (c u).2 R;simpa[incl,vadd_eq_add,add_comm] using y3)
  refine⟨d,W,Set.univ,r2,isOpen_univ,smu _,
   by simp[W,j,f.left_inv p1],h6,Y,y0,fun G r1 _=>?_⟩
  let g:O n->O k:=fun y=>c.symm (a.S.direction.orthogonalProjection (y-j));have r:Continuous g :=c.symm.continuous.comp ((a.S.direction.orthogonalProjection).continuous.comp (cid.sub cc0));let Vopen:Set M:=f.source∩f⁻¹' (g⁻¹' ball (0:O k) G);have i1:iO Vopen :=f.continuousOn.isOpen_inter_preimage f.open_source (isOpen_ball.preimage r);obtain⟨Uopen,i2,p2⟩:=a.b.isEmbedding.isOpen_iff.mp i1;have f0:a.j e∈Uopen:=(by have:e∈Vopen:=⟨p1,by simp[g,j,r1]⟩;rw[<-p2] at this;exact this);obtain⟨δ,y6,X⟩:=mOi.mp i2 (a.j e) f0;refine⟨δ,y6,fun y ⟨y8,y7⟩=>?_⟩;rcases y8 with ⟨p,z0,rfl⟩;have x9:p∈Vopen:=(by rw[<-p2];exact X y7);have r0:f p∈a.S:=(t4 a.S a.haff x9.1).mpr z0;refine⟨g (f p),x9.2,?_⟩;have h4:f p-j∈a.S.direction:=vMd r0 R;have t0:a.S.direction.orthogonalProjection (f p-j)=⟨f p-j,h4⟩ :=oPs ⟨f p-j,h4⟩;have y4:j+incl (g (f p))=f p:=(by dsimp only[incl,g,clca];rw[t0];change j+(c (c.symm ⟨f p-j,h4⟩):O n)=f p;rw[c.apply_symm_apply];change j+(f p-j)=f p;abel);dsimp only[W];rw[y4,f.left_inv x9.1]
 obtain⟨t,s,q,h5,Q,w,P,Z⟩ :=v5 (ord:=2) (by omega) o U
 have u1:∀i,MF Q0 ((SC Zset).H i):=by
  let b:O a.N≃L[J](Fin a.N->J):=eE (Fin a.N) J;let Y':Set (Fin a.N->J):=b '' h;let U':Set (Fin a.N->J):=b '' t
  let r':C(U',Y') :=
   ⟨fun x'=>⟨b (s (b.symm x'.1)),⟨s (b.symm x'.1),w _ (by rcases x'.2 with ⟨x,hx,w0⟩;rw[<-w0,b.symm_apply_apply];exact hx),rfl⟩⟩,(b.continuous.comp (Q.continuousOn.comp_continuous (b.symm.continuous.comp csv) (fun x'=>by rcases x'.2 with ⟨x,hx,w0⟩;change b.symm x'.1∈t;rw[<-w0,b.symm_apply_apply];exact hx))).subtype_mk _⟩
  have c0:∀y':Y',r' ⟨y'.1,image_mono h5 y'.2⟩=y':=fun y'=>(by rcases y' with ⟨_,⟨y,hy,rfl⟩⟩;apply se;change b (s (b.symm (b y)))=b y;rw[b.symm_apply_apply,P y hy]);have p0:=(u6 (o.image b.continuous) (b.toHomeomorph.isOpenMap _ q) (image_mono h5) r' c0).1;have u0:Topology.IsClosedEmbedding (fun z:Zset=>b (a.j z.1)) :=(b.toHomeomorph.isClosedEmbedding.comp a.b).comp l.isClosedEmbedding_subtypeVal;have h7:sRg (fun z:Zset=>b (a.j z.1))=Y':=(by ext v;simp[Y',h])
  let f1:Zset≃ₜY' :=
   u0.toHomeomorph.trans (Homeomorph.setCongr h7)
  exact fun i=>(u9 (v1 f1)).2.1 i |>.mpr (p0 i)
 exact⟨t,s,q,h5,Q,w,P,Z,u1⟩
lemma w1 {d m:ℕ}{h:O d->O m}{x c e:O d}{i l:J}(o:0<=l)(p:c∈ball x i)(r:e∈ball x i)(w:∀z∈ball x i,DA J h z)(F:∀a∈ball x i,∀b∈ball x i,‖fderiv J h a-fderiv J h b‖<=l*‖a-b‖) :
  ‖(h e-h c)-fderiv J h c (e-c)‖<=l*‖e-c‖^2:=by
 let f:J->O m:=fun g=>h (c+g•(e-c))-g•fderiv J h c (e-c);have k:∀g∈Icc (0:J) 1,c+g•(e-c)∈ball x i:=fun g j=>(by have G:c+g•(e-c)=(1-g)•c+g•e:=(by rw[sub_smul,os,smul_sub];abel);rw[G];exact (convex_ball x i) p r (by linarith [j.2]) j.1 (by ring))
 have y:∀g∈Icc (0:J) 1,
   HD f (fderiv J h (c+g•(e-c)) (e-c)-fderiv J h c (e-c)) g:=fun g j=>by
  have u:HD (fun t:J=>c+t•(e-c)) (e-c) g:=(by have G:=((hasDerivAt_id g).smul_const (e-c)).const_add c;rwa[os] at G);have v:HD (fun t:J=>t•fderiv J h c (e-c)) (fderiv J h c (e-c)) g:=(by have G:=(hasDerivAt_id g).smul_const (fderiv J h c (e-c));rwa[os] at G);exact ((w _ (k g j)).hasFDerivAt.comp_hasDerivAt g u).sub v
 have s:∀g∈Icc (0:J) 1,
   ‖fderiv J h (c+g•(e-c)) (e-c)-fderiv J h c (e-c)‖<=l*‖e-c‖^2:=fun g j=>by
  calc ‖fderiv J h (c+g•(e-c)) (e-c)-fderiv J h c (e-c)‖
      = ‖(fderiv J h (c+g•(e-c))-fderiv J h c) (e-c)‖:=rfl
    _<=‖fderiv J h (c+g•(e-c))-fderiv J h c‖*‖e-c‖:=lOn _ _
    _<=(l*‖(c+g•(e-c))-c‖)*‖e-c‖ :=
        mlr (F _ (k g j) c p) (nn _)
    _=l*(g*‖e-c‖)*‖e-c‖:=by rw[aSc,nSm,rNn j.1]
    _<=l*(1*‖e-c‖)*‖e-c‖ :=
        mlr (mll (mlr j.2 (nn _)) o) (nn _)
    _=l*‖e-c‖^2:=by ring
 have q:=(convex_Icc (0:J) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun g j=>(y g j).hasDerivWithinAt) s ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩;have L:f 1=h e-fderiv J h c (e-c):=(by dsimp only[f];rw[os,os,add_sub_cancel]);have P:f 0=h c:=(by dsimp only[f];rw[zs,zs,az,sZ]);have n:f 1-f 0=(h e-h c)-fderiv J h c (e-c):=(by rw[L,P];abel);rw[n,sZ,norm_one,mO] at q;exact q
lemma w2 {d m:ℕ}{f:O d->O m}{U:Set (O d)}{x0:O d}{r:J}(o:0 < r)(n:iO U)(h:closedBall x0 r⊆U)(g:CDO J 2 f U) : ∃L K:J,0<=L/\0<=K/\(∀z∈ball x0 r,‖fderiv J f z‖<=L)/\
   (∀b∈ball x0 r,∀a∈ball x0 r,‖fderiv J f b-fderiv J f a‖<=K*‖b-a‖):=by
 have j:ContinuousOn (fun z=>‖fderiv J f z‖) (closedBall x0 r):=fun z hz =>(continuous_norm.continuousAt.comp ((g.contDiffAt (n.mem_nhds (h hz))).fderiv_right (m:=1) (by norm_num)).continuousAt).continuousWithinAt;have i:ContinuousOn (fun z=>‖fderiv J (fderiv J f) z‖) (closedBall x0 r):=fun z hz=>(by have s:CDA J 1 (fderiv J f) z:=(g.contDiffAt (n.mem_nhds (h hz))).fderiv_right (m:=1) (by norm_num);exact (continuous_norm.continuousAt.comp (s.fderiv_right (m:=0) (by norm_num)).continuousAt).continuousWithinAt);obtain⟨q,_,l⟩:=(isCompact_closedBall x0 r).exists_isMaxOn (Metric.nonempty_closedBall.mpr o.le) j;obtain⟨p,_,k⟩:=(isCompact_closedBall x0 r).exists_isMaxOn (Metric.nonempty_closedBall.mpr o.le) i;refine⟨max ‖fderiv J f q‖ 0,max ‖fderiv J (fderiv J f) p‖ 0,le_max_right _ _,le_max_right _ _,fun z hz=>(l (bscb hz)).trans (le_max_left _ _),fun b e a c=>(convex_ball x0 r).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>((g.contDiffAt (n.mem_nhds (h (bscb hz)))).fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)) (fun z hz=>(k (bscb hz)).trans (le_max_left _ _)) c e⟩
lemma w3 {n N:ℕ}{F:O N->O n}{b:O n->O N}{xc x a:O n}{i:O N}{j G LF KF r o s:J}(f2:0<=LF)(Q:0<=KF)(W:0<=o)(hs:s∈Icc (0:J) 1)(d:x∈ball xc j)(p:a∈ball xc j)(f:b x∈ball i G)(R:b a∈ball i G)(y:∀v∈ball i G,DA J F v)(h:∀z∈ball xc j,DA J b z)(h0:∀v∈ball i G,‖fderiv J F v‖<=LF)(h5:∀i1∈ball i G,∀i0∈ball i G,‖fderiv J F i1-fderiv J F i0‖<=KF*‖i1-i0‖)(V:∀z∈ball xc j,‖fderiv J b z‖<=r)(X:∀h7∈ball xc j,∀h6∈ball xc j,‖fderiv J b h7-fderiv J b h6‖<=o*‖h7-h6‖)(q:∀z∈ball xc j,F (b z)=z) : ‖F ((1-s)•b x+s•b a)-((1-s)•x+s•a)‖ ≤
   s*(LF*o+KF*r^2+1)*‖a-x‖^2:=by
 let e:J->O N:=fun c=>(1-c)•b x+c•b a;have w:∀c∈Icc (0:J) 1,e c∈ball i G:=fun c l =>(convex_ball i G) f R (by linarith [l.2]) l.1 (by ring);let g:J->O n:=fun c=>F (e c)-((1-c)•x+c•a)
 have T:∀c∈Icc (0:J) 1,
   HD g (fderiv J F (e c) (b a-b x)-(a-x)) c:=fun c l=>by
  have f0:HD e (b a-b x) c:=(by have h1:HD (fun t:J=>(1-t)•b x) ((-1:J)•b x) c:=(by have Z:=((hasDerivAt_const c (1:J)).sub (hasDerivAt_id c)).smul_const (b x);rwa[zero_sub] at Z);have h2:HD (fun t:J=>t•b a) ((1:J)•b a) c :=(hasDerivAt_id c).smul_const (b a);have h3:=h1.add h2;have h4:(-1:J)•b x+(1:J)•b a=b a-b x:=(by rw[neg_one_smul,os];abel);rwa[h4] at h3);have f1:HD (fun t:J=>(1-t)•x+t•a) (a-x) c:=(by have h1:HD (fun t:J=>(1-t)•x) ((-1:J)•x) c:=(by have Z:=((hasDerivAt_const c (1:J)).sub (hasDerivAt_id c)).smul_const x;rwa[zero_sub] at Z);have h2:HD (fun t:J=>t•a) ((1:J)•a) c :=(hasDerivAt_id c).smul_const a;have h3:=h1.add h2;have h4:(-1:J)•x+(1:J)•a=a-x:=(by rw[neg_one_smul,os];abel);rwa[h4] at h3);exact ((y _ (w c l)).hasFDerivAt.comp_hasDerivAt c f0).sub f1
 have P:∀v:O n,fderiv J F (b x) (fderiv J b x v)=v:=fun v=>(by have p2:(F∘b) =ᶠ[𝓝 x] id:=eEm (isOpen_ball.mem_nhds d) q;have Y:=fderiv_comp x (y _ f) (h x d);rw[p2.fderiv_eq,fderiv_id] at Y;exact (DFunLike.congr_fun Y v).symm);have u:‖(b a-b x)-fderiv J b x (a-x)‖<=o*‖a-x‖^2 :=w1 W d p h X;have U:‖b a-b x‖<=r*‖a-x‖ :=(convex_ball xc j).norm_image_sub_le_of_norm_fderiv_le h V d p
 have i2:∀c∈Icc (0:J) 1,
   ‖fderiv J F (e c) (b a-b x)-(a-x)‖<=(LF*o+KF*r^2+1)*‖a-x‖^2:=fun c l=>by
  let k:=b a-b x
  have c0:fderiv J F (e c) k-(a-x) =
    (fderiv J F (e c)-fderiv J F (b x)) k+fderiv J F (b x) (k-fderiv J b x (a-x)):=by
   rw[ContinuousLinearMap.sub_apply,mB (fderiv J F (b x)) k,P (a-x)];abel
  have h1:‖(fderiv J F (e c)-fderiv J F (b x)) k‖<=KF*r^2*‖a-x‖^2:=by
   have L:e c-b x=c•k:=(by dsimp only[e,k];rw[sub_smul,os,smul_sub];abel)
   calc ‖(fderiv J F (e c)-fderiv J F (b x)) k‖
       ≤‖fderiv J F (e c)-fderiv J F (b x)‖*‖k‖:=lOn _ _
     _<=(KF*‖e c-b x‖)*‖k‖:=mlr (h5 _ (w c l) _ f) (nn _)
     _=KF*(c*‖k‖)*‖k‖:=by rw[L,nSm,rNn l.1]
     _<=KF*(1*‖k‖)*‖k‖ :=
         mlr (mll (mlr l.2 (nn _)) Q) (nn _)
     _=KF*‖k‖^2:=by ring
     _<=KF*(r*‖a-x‖)^2:=mll (pow_le_pow_left₀ (nn _) U 2) Q
     _=KF*r^2*‖a-x‖^2:=by ring
  have h2:‖fderiv J F (b x) (k-fderiv J b x (a-x))‖<=LF*o*‖a-x‖^2:=by
   calc ‖fderiv J F (b x) (k-fderiv J b x (a-x))‖
       ≤‖fderiv J F (b x)‖*‖k-fderiv J b x (a-x)‖:=lOn _ _
     _<=LF*(o*‖a-x‖^2):=mul_le_mul (h0 _ f) u (nn _) f2
     _=LF*o*‖a-x‖^2:=by ring
  rw[c0]
  calc ‖(fderiv J F (e c)-fderiv J F (b x)) k+fderiv J F (b x) (k-fderiv J b x (a-x))‖
      ≤‖(fderiv J F (e c)-fderiv J F (b x)) k‖+‖fderiv J F (b x) (k-fderiv J b x (a-x))‖:=nAl _ _
    _<=KF*r^2*‖a-x‖^2+LF*o*‖a-x‖^2:=add_le_add h1 h2
    _<=(LF*o+KF*r^2+1)*‖a-x‖^2:=by nlinarith [sq_nonneg ‖a-x‖]
 have p0:=(convex_Icc (0:J) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun c l=>(T c l).hasDerivWithinAt) i2 ⟨le_rfl,zero_le_one⟩ hs;have p1:g 0=0:=(by dsimp only[g,e];rw[sZ,os,zs,az,os,zs,az,q x d,sS]);rw[p1,sZ,sZ,rNn hs.1] at p0;linarith
lemma w4 (a:GC n M)(R:RM a){z9:Set (O a.N)}{i:O a.N->O a.N}(hl:iO z9)(we:a.j '' {p:M|chM n p p∈a.S}⊆z9)(y7:∀x∈z9,i x∈a.j '' {p:M|chM n p p∈a.S})(y6:∀x∈z9,∀y∈a.j '' {p:M|chM n p p∈a.S},‖x-i x‖<=‖x-y‖){b:M}(h5:b∈({p:M|chM n p p∈a.S}:Set M)) : ∃W:Set M,iO W/\b∈W/\∀p∈W,a.j p∈z9/\∀s∈Icc (0:J) 1,(1-s)•a.j p+s•i (a.j p)∈R.U_M/\
     a.w (R.projM ((1-s)•a.j p+s•i (a.j p)))<=a.w p:=by
 rcases R with ⟨wx,_,k,_,_,_,_,_,_,_,e,_,x9,_,_⟩;let Zset:Set M:={p:M|chM n p p∈a.S};let ww:Set (O a.N):=a.j '' Zset;let Pp:O n→L[J]O n:=a.S.directionᗮ.subtypeL.comp a.S.directionᗮ.orthogonalProjection;have f1:∀v:O n,‖Pp v‖<=‖v‖:=fun v=>a.S.directionᗮ.norm_orthogonalProjection_apply_le v;have y9:∀y∈a.S,Pp (y-a.f)=0:=fun y hy=>(by change (a.S.directionᗮ.orthogonalProjection (y-a.f):O n)=0;rw[ZeroMemClass.coe_eq_zero,Submodule.orthogonalProjection_eq_zero_iff,orthogonal_orthogonal];exact vMd hy a.hx1);have y0:∀y:O n,y-Pp (y-a.f)∈a.S:=fun y=>(by have wd:(y-Pp (y-a.f))-a.f∈a.S.direction:=(by have h1:(y-Pp (y-a.f))-a.f=(y-a.f)-Pp (y-a.f):=(by abel);rw[h1];have h0:Pp ((y-a.f)-Pp (y-a.f))=0:=(by rw[mB];have wr:Pp (Pp (y-a.f))=Pp (y-a.f):=(by change (a.S.directionᗮ.orthogonalProjection (a.S.directionᗮ.orthogonalProjection (y-a.f):O n):O n)=_;rw[oPs];rfl);rw[wr,sS]);change (a.S.directionᗮ.orthogonalProjection _:O n)=0 at h0;rw[ZeroMemClass.coe_eq_zero,Submodule.orthogonalProjection_eq_zero_iff,orthogonal_orthogonal] at h0;exact h0);have:=vAm wd a.hx1;simpa[vadd_eq_add] using this);let f:=chM n b;let X:=f b;have vv:=mcs (O n) b;have hxc:=f.map_source vv;obtain⟨C,r2,wz,vh,vg,z5,_,v0,hj,vq,qf⟩:=a.y b h5;obtain⟨vi,o,qo,qg,r0,vb⟩:=x9 b;obtain⟨wg,vk,ho⟩:=mOi.mp (o.inter hl) (a.j b) ⟨qo,we ⟨b,h5,rfl⟩⟩;let qu:J:=wg/2;have qj:0 < qu:=half_pos vk;have j:closedBall (a.j b) qu⊆vi∩z9 :=(Metric.closedBall_subset_ball (half_lt_self vk)).trans ho;let F:O a.N->O n:=f∘k;have h7:CDO J 2 F vi:=vb;obtain⟨LF,KF,hb,vc,hd,vd⟩ :=w2 qj o (j.trans Set.inter_subset_left) h7;let γ:O n->O a.N:=a.j∘f.symm;have hg:CA γ X :=((a.a b).1.contDiffAt (f.open_target.mem_nhds hxc)).continuousAt;have qw:γ X=a.j b:=(by change a.j (f.symm (f b))=a.j b;rw[f.left_inv vv]);let h:J:=vh/2;have G:0 < h:=half_pos v0;have w:closedBall X h⊆ball X vh :=Metric.closedBall_subset_ball (half_lt_self v0);have d:closedBall X h⊆f.target:=w.trans hj;obtain⟨qv,wy,vy,qk,z0,ql⟩ :=w2 G f.open_target d ((a.a b).1.of_le (by norm_num));let r:J:=LF*qv+1;let w0:J:=LF*wy+KF*qv^2+1;let c:J:=w0*r^2;let T:J:=r+c+1;let f0:J:=C*(4*T+3*c)+1;have vl:0 < r:=(by positivity);have z8:0 < w0:=(by positivity);have i2:0 < c:=(by positivity);have z7:0 < T:=(by positivity);have i0:0 < f0:=(by positivity);have hq:∀x∈ball X h,F (γ x)=x:=fun x hx=>(by change f (k (a.j (f.symm x)))=x;rw[e,f.right_inv (d (bscb hx))])
 have t0:∃f2:J,0 < f2/\f2<=qu/3/\
   ∀v∈ball (a.j b) f2,F v∈ball X h:=by
  have vf:CA F (a.j b) :=(h7.contDiffAt (o.mem_nhds qo)).continuousAt;have wv:F (a.j b)=X:=(by change f (k (a.j b))=f b;rw[e]);have qs:ball X h∈𝓝 (F (a.j b)):=(by rw[wv];exact ball_mem_nhds X G);obtain⟨rF,wo,qd⟩:=Metric.mem_nhds_iff.mp (vf.preimage_mem_nhds qs);exact⟨min rF (qu/3),lt_min wo (by positivity),min_le_right _ _,fun v hv=>qd (bsb (min_le_left _ _) hv)⟩
 obtain⟨f2,qi,h6,y8⟩:=t0
 have qx:∃U:J,0 < U/\U<=h/2/\
   ∀x∈ball X U,γ x∈ball (a.j b) (f2/2):=by
  have qs:ball (a.j b) (f2/2)∈𝓝 (γ X):=(by rw[qw];exact ball_mem_nhds (a.j b) (half_pos qi));obtain⟨ra,wn,qc⟩:=Metric.mem_nhds_iff.mp (hg.preimage_mem_nhds qs);exact⟨min ra (h/2),lt_min wn (half_pos G),min_le_right _ _,fun x hx=>qc (bsb (min_le_left _ _) hx)⟩
 obtain⟨U,y3,z3,y2⟩:=qx;let Y:J:=min U (min (r2/f0) (min (1/(c+1)) (h/4)));have z4:0 < Y:=lt_min y3 (lt_min (div_pos z5 i0) (lt_min (by positivity) (by positivity)));let W:Set M:=f.source∩f⁻¹' ball X Y;have qh:iO W:=f.continuousOn.isOpen_inter_preimage f.open_source mob;refine⟨W,qh,⟨vv,mem_ball_self z4⟩,fun p ⟨ha,qe⟩=>?_⟩;let x:=f p;have p0:x∈ball X Y:=qe;have u0:x∈ball X U:=bsb (min_le_left _ _) p0;have p1:x∈ball X h:=bsb (z3.trans (half_le_self G.le)) u0;have Z:γ x=a.j p:=(by change a.j (f.symm (f p))=a.j p;rw[f.left_inv ha]);have Q:a.j p∈ball (a.j b) (f2/2):=Z ▸ y2 x u0;have r1:a.j p∈z9:=(j (bscb (bsb (by linarith) Q))).2;refine⟨r1,fun s hs=>?_⟩;have V:i (a.j p)∈ball (a.j b) f2:=(by have wk:dist (i (a.j p)) (a.j b) ≤ dist (i (a.j p)) (a.j p)+dist (a.j p) (a.j b):=dist_triangle _ _ _;have wj:dist (i (a.j p)) (a.j p)<=dist (a.j p) (a.j b):=(by rw[dist_comm,dEq,dEq];exact y6 (a.j p) r1 (a.j b) ⟨b,h5,rfl⟩);have h1:dist (a.j p) (a.j b) < f2/2:=mmb.mp Q;rw[mmb];linarith);let z2:J->O a.N:=fun τ=>(1-τ)•a.j p+τ•i (a.j p);have p2:∀τ∈Icc (0:J) 1,z2 τ∈ball (a.j b) f2:=fun τ wh=>(by have vs:=convex_ball (a.j b) f2;have h1:a.j p∈ball (a.j b) f2 :=bsb (by linarith) Q;exact vs h1 V (by linarith [wh.2]) wh.1 (by ring));have qb:z2 s∈wx :=qg (j (bscb (bsb (h6.trans (by linarith)) (p2 s hs)))).1;refine⟨qb,?_⟩;let l:O n:=F (i (a.j p));have hh:l∈ball X h:=y8 _ V;have vn:l∈a.S:=(by rcases y7 (a.j p) r1 with ⟨q,wp,z1⟩;have y1:q∈f.source:=(by have vu:i (a.j p)∈vi:=(j (bscb (bsb (h6.trans (by linarith)) V))).1;have:=r0 _ vu;rwa[<-z1,e q] at this);have qz:l=f q:=(by change f (k (i (a.j p)))=f q;rw[<-z1,e q]);rw[qz];exact (t4 a.S a.haff y1).mpr wp);have qm:γ l=i (a.j p):=(by rcases y7 (a.j p) r1 with ⟨q,_,z1⟩;have y1:q∈f.source:=(by have vu:i (a.j p)∈vi:=(j (bscb (bsb (h6.trans (by linarith)) V))).1;have:=r0 _ vu;rwa[<-z1,e q] at this);change a.j (f.symm (f (k (i (a.j p)))))=i (a.j p);rw[<-z1,e q,f.left_inv y1]);set u:=Pp (x-a.f);have P:‖u‖ < Y:=(by have h3:‖u‖<=‖x-X‖:=(by have ws:u=Pp (x-X):=(by have:x-a.f=(x-X)+(X-a.f):=(by abel);dsimp only[u];rw[this,ma,y9 X h5,az]);rw[ws];exact f1 (x-X));exact lt_of_le_of_lt h3 (by simpa[mmb,dEq] using p0))
 have hf:‖i (a.j p)-a.j p‖<=qv*‖u‖:=by
  let x':O n:=x-u
  have u1:x'∈ball X h:=by
   rw[mmb,dEq];have h1:x'-X=(x-X)-u:=(by dsimp only[x'];abel);have h2:‖x-X‖ < Y:=(by simpa[mmb,dEq] using p0);have h3:Y<=h/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
   calc ‖x'-X‖=‖(x-X)-u‖:=by rw[h1]
     _<=‖x-X‖+‖u‖:=norm_sub_le _ _
     _ < Y+Y:=add_lt_add h2 P
     _ < h:=by linarith
  have vo:γ x'∈ww:=(by have ht:x'∈f.target:=d (bscb u1);refine⟨f.symm x',?_,rfl⟩;have qr:f.symm x'∈f.source:=f.map_target ht;exact (t4 a.S a.haff qr).mp (by rw[f.right_inv ht];exact y0 x));have vr:‖i (a.j p)-a.j p‖<=‖γ x'-a.j p‖:=(by rw[norm_sub_rev (i (a.j p)),norm_sub_rev (γ x')];exact y6 (a.j p) r1 (γ x') vo)
  have vj:‖γ x'-γ x‖<=qv*‖x'-x‖ :=(convex_ball X h).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>((a.a b).1.contDiffAt (f.open_target.mem_nhds (d (bscb hz)))).differentiableAt (by simp))
    z0 p1 u1
  have vz:‖x'-x‖=‖u‖:=(by have:x'-x=-u:=(by dsimp only[x'];abel);rw[this,norm_neg]);rw[Z,vz] at vj;exact vr.trans vj
 have y5:‖l-x‖<=r*‖u‖:=by
  have qp:‖F (i (a.j p))-F (a.j p)‖<=LF*‖i (a.j p)-a.j p‖ :=(convex_ball (a.j b) qu).norm_image_sub_le_of_norm_fderiv_le (fun v hv=>(h7.contDiffAt (o.mem_nhds (j (bscb hv)).1)).differentiableAt (by simp))
    hd
    (bsb (by linarith) Q)
    (bsb (by linarith) V)
  have wu:F (a.j p)=x:=(by change f (k (a.j p))=f p;rw[e p]);rw[wu] at qp
  calc ‖l-x‖<=LF*‖i (a.j p)-a.j p‖:=qp
    _<=LF*(qv*‖u‖):=mll hf hb
    _<=r*‖u‖:=by dsimp only[r];nlinarith [nn u]
 let g:J->O n:=fun τ=>F (z2 τ)-((1-τ)•x+τ•l)
 have wc:‖g s‖<=s*w0*‖l-x‖^2:=by
  have qt:=w3 hb vc qk hs p1 hh (by change γ x∈_;rw[Z];exact bsb (by linarith) Q) (by change γ l∈_;rw[qm];exact bsb (by linarith) V) (fun v hv=>(h7.contDiffAt (o.mem_nhds (j (bscb hv)).1)).differentiableAt (by simp)) (fun z hz=>((a.a b).1.contDiffAt (f.open_target.mem_nhds (d (bscb hz)))).differentiableAt (by simp))
   hd vd z0 ql hq
  change ‖F ((1-s)•γ x+s•γ l)-((1-s)•x+s•l)‖<=s*w0*‖l-x‖^2 at qt;rw[Z,qm] at qt;exact qt
 let y:=F (z2 s);let t:J:=1-s;have c0:t∈Icc (0:J) 1:=⟨by linarith [hs.2],by linarith [hs.1]⟩;have vm:y∈ball X vh:=w (bscb (y8 _ (p2 s hs)));have qn:x∈ball X vh:=w (bscb p1)
 have qq:‖g s‖<=s*c*‖u‖^2:=by
  calc ‖g s‖<=s*w0*‖l-x‖^2:=wc
    _<=s*w0*(r*‖u‖)^2:=mll
        (pow_le_pow_left₀ (nn _) y5 2) (mNn hs.1 z8.le)
    _=s*c*‖u‖^2:=by dsimp only[c];ring
 set v:=Pp (y-a.f);have hw:‖v-t•u‖<=s*c*‖u‖^2:=(by have wf:Pp ((t•x+s•l)-a.f)=t•u:=(by have h1:(t•x+s•l)-a.f=t•(x-a.f)+s•(l-a.f):=(by dsimp only[t];rw[smul_sub,smul_sub,sub_smul,sub_smul,os,os];abel);rw[h1,ma,ms,ms,y9 l vn,smul_zero,az]);have h2:v-t•u=Pp (g s):=(by rw[<-wf,<-mB];congr 1;dsimp only[g,y,t];abel);rw[h2];exact (f1 _).trans qq);have i1:c*‖u‖<=1:=(by have h1:Y<=1/(c+1):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _));have h2:‖u‖<=1/(c+1):=P.le.trans h1;have h3:(c+1)*‖u‖<=1:=(le_div_iff₀' (by linarith : (0:J) < c+1)).mp h2;have h4:0<=‖u‖:=nn u;linarith)
 have vp:‖v‖<=2*‖u‖:=by
  have h1:‖v‖<=‖v-t•u‖+‖t•u‖:=by
   calc ‖v‖=‖(v-t•u)+t•u‖:=by rw[sub_add_cancel]
     _<=‖v-t•u‖+‖t•u‖:=nAl _ _
  have h2:‖t•u‖=t*‖u‖:=(by rw[nSm,rNn c0.1])
  have h3:s*c*‖u‖^2<=‖u‖:=by
   calc s*c*‖u‖^2=s*(c*‖u‖)*‖u‖:=by ring
     _<=1*1*‖u‖:=mlr
         (mul_le_mul hs.2 i1 (mNn i2.le (nn u)) zero_le_one) (nn u)
     _=‖u‖:=by ring
  have h4:t*‖u‖<=‖u‖:=mul_le_of_le_one_left (nn u) c0.2;linarith
 have qy:‖y-x‖<=s*T*‖u‖:=by
  have h1:y-x=s•(l-x)+g s:=(by dsimp only[g,y];rw[sub_smul,os,smul_sub];abel);rw[h1];have wi:s*(c*‖u‖)*‖u‖<=s*1*‖u‖ :=mlr (mll i1 hs.1) (nn u);have va:s*(r+1)*‖u‖<=s*T*‖u‖:=(by have wt:r+1<=T:=(by dsimp only[T];linarith);exact mlr (mll wt hs.1) (nn u))
  calc ‖s•(l-x)+g s‖<=‖s•(l-x)‖+‖g s‖:=nAl _ _
    _=s*‖l-x‖+‖g s‖:=by rw[nSm,rNn hs.1]
    _<=s*(r*‖u‖)+s*c*‖u‖^2:=add_le_add (mll y5 hs.1) qq
    _=s*r*‖u‖+s*(c*‖u‖)*‖u‖:=by ring
    _<=s*r*‖u‖+s*1*‖u‖:=by linarith
    _=s*(r+1)*‖u‖:=by ring
    _<=s*T*‖u‖:=va
 have hr:a.w (k (z2 s))=a.w (f.symm y):=(by have qr:k (z2 s)∈f.source:=r0 _ (j (bscb (bsb (h6.trans (by linarith)) (p2 s hs)))).1;change a.w (k (z2 s))=a.w (f.symm (f (k (z2 s))));rw[f.left_inv qr]);have y4:a.w p=a.w (f.symm x):=(by change a.w p=a.w (f.symm (f p));rw[f.left_inv ha]);have wb:=qf x qn y vm t c0;have hk:r2*‖u‖^2<=a.w p:=(by rw[y4];exact (vq x qn).1);have z6:f0*‖u‖<=r2:=(by have h1:Y<=r2/f0:=(min_le_right _ _).trans (min_le_left _ _);have h2:‖u‖<=r2/f0:=P.le.trans h1;exact (le_div_iff₀' i0).mp h2)
 have vx:C*(‖y-x‖*‖v‖^2+‖v-t•u‖*(‖v‖+t*‖u‖))<=s*a.w p:=by
  have h1:‖y-x‖*‖v‖^2<=(s*T*‖u‖)*(2*‖u‖)^2 :=mul_le_mul qy (pow_le_pow_left₀ (nn _) vp 2) (sq_nonneg _) (mNn (mNn hs.1 z7.le) (nn u));have h2:‖v-t•u‖*(‖v‖+t*‖u‖)<=(s*c*‖u‖^2)*(3*‖u‖):=(by have wa:‖v‖+t*‖u‖<=3*‖u‖:=(by have:t*‖u‖<=‖u‖:=mul_le_of_le_one_left (nn u) c0.2;linarith);exact mul_le_mul hw wa (add_nonneg (nn _) (mNn c0.1 (nn _))) (mNn (mNn hs.1 i2.le) (sq_nonneg _)))
  have h3:C*(‖y-x‖*‖v‖^2+‖v-t•u‖*(‖v‖+t*‖u‖))<=s*f0*‖u‖^3:=by
   have qa:‖y-x‖*‖v‖^2+‖v-t•u‖*(‖v‖+t*‖u‖) ≤
     s*(4*T+3*c)*‖u‖^3:=by linarith
   have wl:C*(‖y-x‖*‖v‖^2+‖v-t•u‖*(‖v‖+t*‖u‖)) ≤
     C*(4*T+3*c)*(s*‖u‖^3):=by
    have:=mll qa vg.le;linarith
   have ve:C*(4*T+3*c)<=f0:=(by dsimp only[f0];linarith);have wq:0<=s*‖u‖^3:=mNn hs.1 (pow_nonneg (nn _) 3);have h4:=mlr ve wq;linarith
  calc C*(‖y-x‖*‖v‖^2+‖v-t•u‖*(‖v‖+t*‖u‖))
      ≤ s*(f0*‖u‖)*‖u‖^2:=by linarith
    _<=s*r2*‖u‖^2:=mlr (mll z6 hs.1) (sq_nonneg _)
    _=s*(r2*‖u‖^2):=by ring
    _<=s*a.w p:=mll hk hs.1
 rw[hr];have wm:t^2+s<=1:=(by have h1:0<=s*(1-s):=mNn hs.1 (by linarith [hs.2]);dsimp only[t];linarith);have vw:(t^2+s)*a.w p<=1*a.w p :=mlr wm (a.q p);rw[<-y4] at wb;linarith
lemma w5 (b:GC n M)(R:RM b) :
  let Zset:Set M:={p:M|chM n p p∈b.S}
  (∀i,MF Q0 ((SC Zset).H i))/\
  ∃f:J,0 < f/\∀a:J,0 < a->a<=f->
    Ne0 (Hq0 {p:M|b.w p < a} Zset):=by
 intro Zset;obtain⟨h3,r,F,h2,X,w,V,G,f0⟩:=v9 b;have d:∀h∈Zset,∃W:Set M,iO W/\h∈W/\∀p∈W,b.j p∈h3/\∀s∈Icc (0:J) 1,(1-s)•b.j p+s•r (b.j p)∈R.U_M/\b.w (R.projM ((1-s)•b.j p+s•r (b.j p)))<=b.w p :=fun h g=>w4 b R F h2 w G g;rcases R with ⟨h6,_,k,_,_,_,_,_,_,u,j,_,_,_,_⟩;let Utub:Set M:=⋃ (h:M) (g:h∈Zset),cc (d h g);have v:iO Utub :=isOpen_iUnion fun h=>isOpen_iUnion fun g=>(ccs (d h g)).1
 have e:∀p∈Utub,b.j p∈h3/\∀s∈Icc (0:J) 1,(1-s)•b.j p+s•r (b.j p)∈h6/\
    b.w (k ((1-s)•b.j p+s•r (b.j p)))<=b.w p:=fun p hp=>by
  rcases miU2.mp hp with ⟨h,g,h5⟩;exact (ccs (d h g)).2.2 p h5
 have U:∃f:J,0 < f/\∀p:M,b.w p<=f->p∈Utub:=by
  by_cases hK:(Utubᶜ:Set M).Nonempty
  . obtain⟨pm,Q,P⟩:=v.isClosed_compl.isCompact.exists_isMinOn hK b.o.continuousOn;have L:0 < b.w pm:=(by apply lt_of_le_of_ne (b.q pm);intro h0;have Z:pm∈Zset:=(b.s pm).mp h0.symm;exact Q (miU2.mpr ⟨pm,Z,(ccs (d pm Z)).2.1⟩));refine⟨b.w pm/2,half_pos L,fun p hp=>?_⟩
    by_contra hnot;have h7:b.w pm<=b.w p:=P hnot;linarith
  . refine⟨1,one_pos,fun p _=>by by_contra hnot;exact hK ⟨p,hnot⟩⟩
 obtain⟨f,o,t⟩:=U;refine⟨f0,f,o,fun a Y c0=>?_⟩;let Ua:Set M:={p:M|b.w p < a};have y:Zset⊆Ua:=fun p Z=>(by change b.w p < a;rw[(b.s p).mpr Z];exact Y);have c:∀p∈Ua,p∈Utub:=fun p hp=>t p (le_trans (le_of_lt hp) c0);let l:Set Ua:={p:Ua|p.1∈Zset}
 have T:Continuous (fun q:uI×Ua =>
   k ((1-q.1.1)•b.j q.2.1+q.1.1•r (b.j q.2.1))) :=
  u.comp_continuous (((cc0.sub (cc1 cf1)).smul (b.b.continuous.comp (cc1 cf2))).add ((cc1 cf1).smul (X.continuousOn.comp_continuous (b.b.continuous.comp (cc1 cf2)) (fun q=>(e q.2.1 (c q.2.1 q.2.2)).1)))) (fun q=>(e q.2.1 (c q.2.1 q.2.2)).2 q.1.1 q.1.2 |>.1)
 let H:C(uI×Ua,Ua) :=
  ⟨fun q=>⟨k ((1-q.1.1)•b.j q.2.1+q.1.1•r (b.j q.2.1)),lt_of_le_of_lt ((e q.2.1 (c q.2.1 q.2.2)).2 q.1.1 q.1.2).2 q.2.2⟩,T.subtype_mk _⟩
 have h0:∀p:Ua,H (0,p)=p:=fun p=>se (by change k ((1-(0:J))•b.j p.1+(0:J)•r (b.j p.1))=p.1;rw[sZ,os,zs,az,j p.1]);have h1:∀p:Ua,H (1,p)∈l:=fun p=>(by change k ((1-(1:J))•b.j p.1+(1:J)•r (b.j p.1))∈Zset;rw[sS,zs,zA,os];rcases w _ (e p.1 (c p.1 p.2)).1 with ⟨q,h4,f1⟩;rw[<-f1,j q];exact h4);have f2:∀z:l,H (1,z.1)=z.1:=fun z=>se (by change k ((1-(1:J))•b.j z.1.1+(1:J)•r (b.j z.1.1))=z.1.1;rw[sS,zs,zA,os,V _ ⟨z.1.1,z.2,rfl⟩,j z.1.1])
 let x:l≃ₜZset :=
  { toFun:=fun z=>⟨z.1.1,z.2⟩
    invFun:=fun z=>⟨⟨z.1,y z.2⟩,z.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    continuous_toFun:=(cc1 csv).subtype_mk _
    continuous_invFun:=((cs1 _).subtype_mk _) }
 exact⟨(v2 H h0 h1 f2).trans (v1 x)⟩
end WithCtx
section CollarAndW
variable {n:ℕ} {M:Type} [TS M] [T2Space M]
 [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M]
lemma w6 (e:GC n M){Q:J}{d:M}(z:e.w d=Q)(t:0 < e.u d) :
  let p:=chM n d;let b:=p d;let L:O n→L[J]J:=fderiv J (e.w∘p.symm) b;let j:O n:=(e.u d)⁻¹•e.g d d
  ∃c:OPH (O n) (O n),b∈c.source/\b∈c.target/\c b=b/\c.symm b=b/\L j=1/\CDA J 3 c b/\CDA J 3 c.symm b/\HasFDerivAt c (ContinuousLinearMap.id J (O n)) b/\HasFDerivAt c.symm (ContinuousLinearMap.id J (O n)) b/\(∀x∈c.source,x∈p.target/\L (c x-b)=e.w (p.symm x)-Q)/\
   (∀y∈c.target,c.symm y∈p.target/\e.w (p.symm (c.symm y))-Q=L (y-b)):=by
 intro p b L j;have X:=mcs (O n) d;have hxc:=p.map_source X;have T:L (e.g d d)=e.u d :=((e.a d).2.2.2 d X).2.2.1.symm;have w:L j=1:=(by dsimp only[j];rw[ms,smul_eq_mul,T,inv_mul_cancel₀ t.ne']);let R:O n->O n:=fun x=>x+((e.w (p.symm x)-Q)-L (x-b))•j;have i:R b=b:=(by dsimp only[R,b];rw[p.left_inv X,z,sS,sS,mz,sZ,zs,az]);have v:CDA J 3 (e.w∘p.symm) b :=(e.a d).2.1.contDiffAt (p.open_target.mem_nhds hxc);have g:CDA J 3 R b :=contDiffAt_id.add (((v.sub contDiffAt_const).sub (L.contDiff.contDiffAt.comp b (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
 have f:HasFDerivAt R (ContinuousLinearMap.id J (O n)) b:=by
  have Y:HasFDerivAt (fun x:O n=>e.w (p.symm x)-Q) L b :=(v.differentiableAt (by simp)).hasFDerivAt.sub_const Q;have h2:HasFDerivAt (fun x:O n=>L (x-b)) L b:=(by have hc:=L.hasFDerivAt.comp b ((hasFDerivAt_id b).sub_const b);rwa[ContinuousLinearMap.comp_id] at hc)
  have f0:HasFDerivAt (fun x:O n=>(e.w (p.symm x)-Q)-L (x-b))
    (0:O n→L[J]J) b:=by
   have:=Y.sub h2;rwa[sS] at this
  have f2:HasFDerivAt (fun x:O n=>((e.w (p.symm x)-Q)-L (x-b))•j)
    (0:O n→L[J]O n) b:=by
   have:=f0.smul_const j;simpa using this
  have f1:=(hasFDerivAt_id b).add f2;rwa[az] at f1
 let a:=g.toOpenPartialHomeomorph R (f':=ContinuousLinearEquiv.refl J (O n)) f (by simp);have q:b∈a.source :=g.mem_toOpenPartialHomeomorph_source (f':=ContinuousLinearEquiv.refl J (O n)) f (by simp);have V:b∈a.target:=(by rw[<-i];exact g.image_mem_toOpenPartialHomeomorph_target (f':=ContinuousLinearEquiv.refl J (O n)) f (by simp));have k:CDA J 3 a.symm b:=(by have h:=g.to_localInverse (f':=ContinuousLinearEquiv.refl J (O n)) f (by simp);rwa[i] at h)
 have s:HasFDerivAt a.symm (ContinuousLinearMap.id J (O n)) b:=by
  have r:DA J a.symm b:=k.differentiableAt (by simp)
  have F:DA J a (a.symm b):=by
   have P:a.symm b=b:=by
    calc a.symm b=a.symm (a b):=by change a.symm b=a.symm (R b);rw[i]
      _=b:=a.left_inv q
   rw[P];exact g.differentiableAt (by simp)
  have h3:(a∘a.symm) =ᶠ[𝓝 b] id :=eEm (a.open_target.mem_nhds V) fun y hy=>a.right_inv hy;have u:=fderiv_comp b F r;rw[h3.fderiv_eq,fderiv_id] at u
  have W:fderiv J a (a.symm b)=ContinuousLinearMap.id J (O n):=by
   have P:a.symm b=b:=by
    calc a.symm b=a.symm (a b):=by change a.symm b=a.symm (R b);rw[i]
      _=b:=a.left_inv q
   rw[P];exact f.fderiv
  rw[W,ContinuousLinearMap.id_comp] at u;rw[u];exact r.hasFDerivAt
 let c:=a.restrOpen (a.source∩p.target) (a.open_source.inter p.open_target);have G:b∈c.source:=⟨q,q,hxc⟩;have Z:∀x,c x=R x:=fun _=>rfl;have l:c b=b:=i;have c0:b∈c.target:=(by rw[<-l];exact c.map_source G)
 have o:c.symm b=b:=by
  calc c.symm b=c.symm (c b):=by rw[l]
    _=b:=c.left_inv G
 have U:∀x:O n,L (R x-b)=e.w (p.symm x)-Q:=fun x=>(by have Y:R x-b=(x-b)+((e.w (p.symm x)-Q)-L (x-b))•j:=(by dsimp only[R];abel);rw[Y,ma,ms,smul_eq_mul,w];ring);refine⟨c,G,c0,l,o,w,g,k,f,s,fun x hx=>⟨hx.2.2,U x⟩,fun y hy=>?_⟩;have h0:=c.map_target hy;refine⟨h0.2.2,?_⟩;have Y:=U (c.symm y);change L (c (c.symm y)-b)=e.w (p.symm (c.symm y))-Q at Y;rw[c.right_inv hy] at Y;exact Y.symm
lemma w7 (b:GC n M){e:O b.N->M}(q:∀p:M,e (b.j p)=p){a:M}{z8:Set (O b.N)}(G:iO z8)(r2:b.j a∈z8)(Y:CDO J 2 (chM n a∘e) z8){ε:J}(h3:0 < b.u a){i:OPH (O n) (O n)}(i1:chM n a a∈i.target)(p1:i (chM n a a)=chM n a a)(F:i.symm (chM n a a)=chM n a a){L:O n→L[J]J}{o:O n}{Pker:O n→L[J]O n}(z2:L=fderiv J (b.w∘cMs n a) (chM n a a))(Z:L o=1)(h4:Pker=ContinuousLinearMap.id J (O n)-L.smulRight o)(r0:CDA J 3 i (chM n a a))(f2:CDA J 3 i.symm (chM n a a))(p2:HasFDerivAt i (ContinuousLinearMap.id J (O n)) (chM n a a))(T:∀y∈i.target,i.symm y∈(chM n a).target/\b.w (cMs n a (i.symm y))-ε=L (y-chM n a a)) :
  let j:=chM n a;let d:=j a
  ∃h6:OPH (O n) (O n),d∈h6.source/\(∀y,h6 y=i (j (e (b.j (j.symm (i.symm (d+Pker (y-d)))) +L (y-d)•b.v (j.symm (i.symm (d+Pker (y-d))))))))/\
   h6 d=d:=by
 intro j d;let c:O n->O n:=fun y =>i (j (e (b.j (j.symm (i.symm (d+Pker (y-d)))) +L (y-d)•b.v (j.symm (i.symm (d+Pker (y-d)))))));let w0:O n→L[J]O n:=Pker+L.smulRight (b.g a a);have W:=mcs (O n) a;have hxc:=j.map_source W
 have k:∀w:O n,Pker w=w-L w•o:=fun w=>by rw[h4];rfl
 have hh:∀w:O n,L (Pker w)=0:=fun w=>(by rw[k,mB,ms,smul_eq_mul,Z,mO,sS]);have u0:d+Pker (d-d)=d:=(by simp);have z5:i.symm (d+Pker (d-d))=d:=(by rw[u0,F])
 have R:b.j (j.symm (i.symm (d+Pker (d-d)))) +
   L (d-d)•b.v (j.symm (i.symm (d+Pker (d-d))))=b.j a:=by
  rw[z5,sS,mz,zs,az,j.left_inv W]
 have r:CDA J 2 c d:=by
  have p0:CDA J 2 (fun y:O n=>d+Pker (y-d)) d :=contDiffAt_const.add (Pker.contDiff.contDiffAt.comp d (contDiffAt_id.sub contDiffAt_const));have r1:CDA J 2 (fun y:O n=>i.symm (d+Pker (y-d))) d :=ContDiffAt.comp (g:=i.symm) d (by rw[u0];exact f2.of_le (by norm_num)) p0;have h7:CDA J 2 (fun y:O n=>b.j (j.symm (i.symm (d+Pker (y-d))))) d :=ContDiffAt.comp (g:=b.j∘j.symm) d (by rw[z5];exact ((b.a a).1.contDiffAt (j.open_target.mem_nhds hxc)).of_le (by norm_num)) r1
  have y2:CDA J 2 (fun y:O n=>b.v (j.symm (i.symm (d+Pker (y-d))))) d:=by
   have z:CDA J 2 (b.v∘j.symm) d:=by
    have y0:CDA J 2 (fderiv J (b.j∘j.symm)) d :=((b.a a).1.contDiffAt (j.open_target.mem_nhds hxc)).fderiv_right (m:=2) (by norm_num);have y3:CDA J 2 (fun x=>b.g a (j.symm x)) d :=((b.a a).2.2.1.contDiffAt (j.open_target.mem_nhds hxc)).of_le (by norm_num)
    have z6:(b.v∘j.symm) =ᶠ[𝓝 d] (fun x=>fderiv J (b.j∘j.symm) x (b.g a (j.symm x))):=by
     filter_upwards [j.open_target.mem_nhds hxc] with x hx
     have z9:=j.map_target hx;have h:=((b.a a).2.2.2 (j.symm x) z9).2.1;rwa[j.right_inv hx] at h
    exact (y0.clm_apply y3).congr_of_eventuallyEq z6
   exact ContDiffAt.comp (g:=b.v∘j.symm) d (by rw[z5];exact z) r1
  have i2:CDA J 2 (fun y:O n =>
    b.j (j.symm (i.symm (d+Pker (y-d)))) +L (y-d)•b.v (j.symm (i.symm (d+Pker (y-d))))) d :=
   h7.add ((L.contDiff.contDiffAt.comp d (contDiffAt_id.sub contDiffAt_const)).smul y2)
  have z4:CDA J 2 (j∘e) (b.j a) :=Y.contDiffAt (G.mem_nhds r2)
  have h5:CDA J 2 (fun y:O n =>
    j (e (b.j (j.symm (i.symm (d+Pker (y-d)))) +L (y-d)•b.v (j.symm (i.symm (d+Pker (y-d))))))) d :=
   ContDiffAt.comp (g:=j∘e) d (by rw[R];exact z4) i2
  have y5:j (e (b.j (j.symm (i.symm (d+Pker (d-d)))) +
    L (d-d)•b.v (j.symm (i.symm (d+Pker (d-d))))))=d:=by
   rw[R,q]
  exact ContDiffAt.comp (g:=i) d (by rw[y5];exact r0.of_le (by norm_num)) h5
 have P:Function.Injective w0:=(by rw[injective_iff_map_eq_zero];intro w hw;have z7:L (w0 w)=0:=(by rw[hw,mz]);have y4:L (b.g a a)=b.u a:=(by rw[z2];exact ((b.a a).2.2.2 a W).2.2.1.symm);have hl:L w*b.u a=0:=(by change L (Pker w+L w•b.g a a)=0 at z7;rw[ma,hh w,zA,ms,smul_eq_mul,y4] at z7;exact z7);have hb:L w=0:=(mul_eq_zero.mp hl).resolve_right h3.ne';change Pker w+L w•b.g a a=0 at hw;rw[k,hb,zs,sZ,zs,az] at hw;exact hw)
 have Q:HasFDerivAt c w0 d:=by
  have V:DA J c d:=r.differentiableAt (by simp)
  have hj:fderiv J c d=w0:=by
   apply ContinuousLinearMap.ext;intro w;have f0:w=Pker w+L w•o:=(by rw[k];abel)
   have f1:∀v:O n,L v=0->fderiv J c d v=v:=fun v hv=>by
    have h1:(fun t:J=>c (d+t•v)) =ᶠ[𝓝 (0:J)] (fun t:J=>d+t•v):=by
     have z1:CA (fun t:J=>d+t•v) 0 :=continuousAt_const.add (continuousAt_id.smul cA0);have z0:{t:J|d+t•v∈i.target}∈𝓝 (0:J) :=z1.preimage_mem_nhds (by simpa using i.open_target.mem_nhds i1)
     filter_upwards [z0] with t ht
     have y7:L ((d+t•v)-d)=0:=(by rw[aSc,ms,hv,smul_zero]);have ha:Pker ((d+t•v)-d)=t•v:=(by rw[k,y7,zs,sZ,aSc]);dsimp only[c];rw[y7,ha,zs,az,q,j.right_inv (T _ ht).1,i.right_inv ht]
    have c0:HD (fun t:J=>c (d+t•v)) (fderiv J c d v) 0:=(by have u:HD (fun t:J=>d+t•v) v 0:=(by have:=((hasDerivAt_id (0:J)).smul_const v).const_add d;rwa[os] at this);have h0:d+(0:J)•v=d:=(by simp);have u1:HasFDerivAt c (fderiv J c d) (d+(0:J)•v):=(by rw[h0];exact V.hasFDerivAt);exact HasFDerivAt.comp_hasDerivAt (f:=fun t:J=>d+t•v) (l:=c) (0:J) u1 u);have v0:HD (fun t:J=>d+t•v) v 0:=(by have:=((hasDerivAt_id (0:J)).smul_const v).const_add d;rwa[os] at this);exact c0.unique (v0.congr_of_eventuallyEq h1)
   have U:fderiv J c d o=b.g a a:=by
    have h1:(fun t:J=>c (d+t•o)) =
      (fun t:J=>i (j (e (b.j a+t•b.v a)))):=by
     funext t;have hg:L ((d+t•o)-d)=t:=(by rw[aSc,ms,smul_eq_mul,Z,mO]);have hk:Pker ((d+t•o)-d)=0:=(by rw[k,hg,aSc,sS]);dsimp only[c];rw[hg,hk,az,F,j.left_inv W]
    have c0:HD (fun t:J=>c (d+t•o)) (fderiv J c d o) 0:=(by have u:HD (fun t:J=>d+t•o) o 0:=(by have:=((hasDerivAt_id (0:J)).smul_const o).const_add d;rwa[os] at this);have h0:d+(0:J)•o=d:=(by simp);have u1:HasFDerivAt c (fderiv J c d) (d+(0:J)•o):=(by rw[h0];exact V.hasFDerivAt);exact HasFDerivAt.comp_hasDerivAt (f:=fun t:J=>d+t•o) (l:=c) (0:J) u1 u);have y8:DA J (j∘e) (b.j a) :=(Y.contDiffAt (G.mem_nhds r2)).differentiableAt (by simp)
    have hd:fderiv J (j∘e) (b.j a) (b.v a)=b.g a a:=by
     have y9:DA J (b.j∘j.symm) d :=((b.a a).1.contDiffAt (j.open_target.mem_nhds hxc)).differentiableAt (by simp)
     have z6:((j∘e)∘(b.j∘j.symm)) =ᶠ[𝓝 d] id:=by
      filter_upwards [j.open_target.mem_nhds hxc] with x hx
      change j (e (b.j (j.symm x)))=x;rw[q,j.right_inv hx]
     have z3:DA J (j∘e) ((b.j∘j.symm) d):=(by change DA J (j∘e) (b.j (j.symm (j a)));rw[j.left_inv W];exact y8);have t0:=fderiv_comp d z3 y9;rw[z6.fderiv_eq,fderiv_id] at t0;have hv:=DFunLike.congr_fun t0 (b.g a a);simp only[clca,ContinuousLinearMap.id_apply] at hv;change b.g a a=fderiv J (j∘e) (b.j (j.symm (j a))) (fderiv J (b.j∘j.symm) (j a) (b.g a a)) at hv;rw[j.left_inv W,← ((b.a a).2.2.2 a W).2.1] at hv;exact hv.symm
    have v0:HD (fun t:J=>i (j (e (b.j a+t•b.v a)))) (b.g a a) 0:=by
     have u:HD (fun t:J=>b.j a+t•b.v a) (b.v a) 0:=(by have:=((hasDerivAt_id (0:J)).smul_const (b.v a)).const_add (b.j a);rwa[os] at this);have h0:b.j a+(0:J)•b.v a=b.j a:=(by simp);have ho:(j∘e) (b.j a)=d:=(by change j (e (b.j a))=j a;rw[q]);have y6:HasFDerivAt (j∘e) (fderiv J (j∘e) (b.j a)) (b.j a+(0:J)•b.v a):=(by rw[h0];exact y8.hasFDerivAt);have y1:=y6.comp_hasDerivAt (0:J) u
     have h2:HasFDerivAt i (ContinuousLinearMap.id J (O n))
       ((j∘e) (b.j a+(0:J)•b.v a)):=by
      rw[h0,ho];exact p2
     have X:=h2.comp_hasDerivAt (0:J) y1;rw[ContinuousLinearMap.id_apply,hd] at X;exact X
    rw[h1] at c0;exact c0.unique v0
   conv_lhs=>rw[f0,ma,ms]
   rw[f1 (Pker w) (hh w),U];rfl
  rw[<-hj];exact V.hasFDerivAt
 let hf:O n≃L[J]O n :=
  (leB w0.toLinearMap ⟨P,LinearMap.injective_iff_surjective.mp P⟩).toContinuousLinearEquiv
 have s:HasFDerivAt c (hf:O n→L[J]O n) d:=Q;let h6:=r.toOpenPartialHomeomorph c s (by simp);have x9:c d=d:=(by dsimp only[c];rw[R,q,p1]);have i0:d∈h6.source:=r.mem_toOpenPartialHomeomorph_source s (by simp);exact⟨h6,i0,fun _=>rfl,x9⟩
lemma w8 (j:GC n M)(R:RM j){ε r1:J}(z7:0 < ε)(t0:0 < r1){e:M}(qp:j.w e=ε)(y1:ε<=j.u e) :
  let dW:Set M:={p:M|j.w p=ε};let c:M->J->M:=fun q u=>R.projM (j.j q+u•j.v q)
  ∃ (Bq:Set M) (k:J) (Vq:Set M),iO Bq/\e∈Bq/\0 < k/\k<=r1/\iO Vq/\e∈Vq/\(∀t∈dW∩Bq,∀s∈dW∩Bq,∀x∈Icc (-k) k,∀v∈Icc (-k) k,c t x=c s v->t=s/\x=v)/\
   (∀p∈Vq,∃q∈dW∩Bq,∃u∈Ioo (-k) k,c q u=p):=by
 rcases R with ⟨vr,_,r2,_,_,_,_,_,_,_,f2,_,i2,_,_⟩;intro dW c;let g:=chM n e;let b:=g e;have hv:=mcs (O n) e;have hxc:=g.map_source hv;have i1:0 < j.u e:=lt_of_lt_of_le z7 y1;obtain⟨a,Y,X,Z,i0,r0,hh,h0,hg,_,y2,l⟩ :=w6 j qp i1;let L:O n→L[J]J:=fderiv J (j.w∘g.symm) b;let i:O n:=(j.u e)⁻¹•j.g e e;obtain⟨vp,G,y6,_,hl,y8⟩:=i2 e;let Pker:O n→L[J]O n:=ContinuousLinearMap.id J (O n)-L.smulRight i;have vo:∀w:O n,L (Pker w)=0:=fun w=>(by change L (w-L w•i)=0;rw[mB,ms,smul_eq_mul,r0,mO,sS]);have y7:b+Pker (b-b)=b:=(by simp);have qi:a.symm (b+Pker (b-b))=b:=(by rw[y7,i0])
 have p1:j.j (g.symm (a.symm (b+Pker (b-b)))) +
   L (b-b)•j.v (g.symm (a.symm (b+Pker (b-b))))=j.j e:=by
  rw[qi,sS,mz,zs,az,g.left_inv hv]
 obtain⟨f0,z8,hf,hx⟩ :=w7 j f2 G y6 y8 i1
   X Z i0 rfl r0 rfl hh h0 hg l
 let d:O n->O j.N:=fun y =>j.j (g.symm (a.symm (b+Pker (y-b)))) +L (y-b)•j.v (g.symm (a.symm (b+Pker (y-b))));have V:∀y,f0 y=a (g (r2 (d y))):=hf;let qh:Set (O n):=f0.source∩a.target;have ho:iO qh:=f0.open_source.inter a.open_target;obtain⟨vq,vd,F⟩:=mOi.mp ho b ⟨z8,X⟩;have Q:CA d b:=(by have h1:CA (fun y:O n=>a.symm (b+Pker (y-b))) b :=ContinuousAt.comp (f:=fun y=>b+Pker (y-b)) (by rw[y7];exact h0.continuousAt) (continuousAt_const.add (Pker.continuous.continuousAt.comp (continuousAt_id.sub cA0)));have h2:=ContinuousAt.comp (f:=fun y=>a.symm (b+Pker (y-b))) (by rw[qi];exact ((j.a e).1.contDiffAt (g.open_target.mem_nhds hxc)).continuousAt) h1;have h3:=ContinuousAt.comp (f:=fun y=>g.symm (a.symm (b+Pker (y-b)))) (by rw[qi,g.left_inv hv];exact j.p.continuousAt) (ContinuousAt.comp (f:=fun y=>a.symm (b+Pker (y-b))) (by rw[qi];exact g.continuousAt_symm hxc) h1);exact h2.add ((L.continuous.continuousAt.comp (continuousAt_id.sub cA0)).smul h3));have qf:d⁻¹' vp∈𝓝 b :=Q.preimage_mem_nhds (by rw[show d b=j.j e from p1];exact G.mem_nhds y6);have z2:(fun y=>g (r2 (d y)))⁻¹' a.source∈𝓝 b:=(by have qg:CA (g∘r2) (j.j e):=(y8.contDiffAt (G.mem_nhds y6)).continuousAt;have qu:=ContinuousAt.comp (f:=d) (by rw[show d b=j.j e from p1];exact qg) Q;exact qu.preimage_mem_nhds (by change a.source∈𝓝 (g (r2 (d b)));rw[show d b=j.j e from p1,f2];exact a.open_source.mem_nhds Y));have z1:(fun y=>b+Pker (y-b))⁻¹' a.target∈𝓝 b :=(continuousAt_const.add (Pker.continuous.continuousAt.comp (continuousAt_id.sub cA0))).preimage_mem_nhds (by change a.target∈𝓝 (b+Pker (b-b));rw[y7];exact a.open_target.mem_nhds X);obtain⟨qz,c0,o⟩:=Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds b vd) (inter_mem qf (inter_mem z2 z1)));let z:J:=qz/2;have hr:0 < z:=half_pos c0;let k:J:=min r1 (z/(2*(‖i‖+1)));have f1:0 < k:=lt_min t0 (by positivity);have z6:k<=r1:=min_le_left _ _;let Bq:Set M:=g.source∩g⁻¹' (a.source∩a⁻¹' ball b (z/2));have z5:iO Bq :=g.continuousOn.isOpen_inter_preimage g.open_source (a.continuousOn.isOpen_inter_preimage a.open_source mob);have z0:e∈Bq:=⟨hv,Y,by rw[Set.mem_preimage,Z];exact mem_ball_self (half_pos hr)⟩
 let U:Set (O n):=ball b z ∩
  ((fun y:O n=>b+Pker (y-b))⁻¹' ball b (z/2)∩{y:O n | |L (y-b)| < k})
 have hj:Continuous (fun y:O n=>b+Pker (y-b)) :=cc0.add (Pker.continuous.comp (cid.sub cc0));have hk:Continuous (fun y:O n=>|L (y-b)|) :=continuous_abs.comp (L.continuous.comp (cid.sub cc0));have p0:iO U :=isOpen_ball.inter ((isOpen_ball.preimage hj).inter (isOpen_lt hk cc0));have x9:b∈U:=⟨mem_ball_self hr,by simpa using half_pos hr,by simpa using f1⟩;have T:U⊆f0.source:=fun y hy =>(F (o (bsb (half_lt_self c0).le hy.1)).1).1;let P:Set (O n):=f0 '' U;have y3:iO P:=f0.isOpen_image_of_subset_source p0 T;have hd:b∈P:=⟨b,x9,hx⟩;let Vq:Set M:=g.source∩g⁻¹' (a.source∩a⁻¹' P);have z4:iO Vq :=g.continuousOn.isOpen_inter_preimage g.open_source (a.continuousOn.isOpen_inter_preimage a.open_source y3);have y9:e∈Vq:=⟨hv,Y,by rw[Set.mem_preimage,Z];exact hd⟩
 have u0:∀q∈dW∩Bq,∀u∈Icc (-k) k,
   let y:=a (g q)+u•i
   y∈ball b z/\
   b+Pker (y-b)=a (g q)/\
   L (y-b)=u/\
   f0 y=a (g (c q u)):=by
  intro q ⟨ve,u1⟩ u hu y;have vn:L (a (g q)-b)=0:=(by have h:=(y2 (g q) u1.2.1).2;rw[g.left_inv u1.1,ve,sS] at h;exact h);have qy:L (y-b)=u:=(by have h1:y-b=(a (g q)-b)+u•i:=(by dsimp only[y];abel);rw[h1,ma,vn,zA,ms,smul_eq_mul,r0,mO]);have vk:b+Pker (y-b)=a (g q):=(by change b+((y-b)-L (y-b)•i)=a (g q);rw[qy];dsimp only[y];abel)
  have qk:y∈ball b z:=by
   rw[mmb,dEq];have h1:y-b=(a (g q)-b)+u•i:=(by dsimp only[y];abel);have h2:‖a (g q)-b‖ < z/2:=(by simpa[mmb,dEq] using u1.2.2);have h3:|u|<=k:=abs_le.mpr ⟨hu.1,hu.2⟩;have h4:k<=z/(2*(‖i‖+1)):=min_le_right _ _;have h5:‖u•i‖<=z/2:=(by rw[nSm,Real.norm_eq_abs];have h6:|u| * (‖i‖+1)<=z/2:=(by have:=(le_div_iff₀' (by positivity : (0:J) < 2*(‖i‖+1))).mp (h3.trans h4);linarith);have h7:|u| * ‖i‖<=|u| * (‖i‖+1):=mll (by linarith) (abs_nonneg u);linarith)
   calc ‖y-b‖=‖(a (g q)-b)+u•i‖:=by rw[h1]
     _<=‖a (g q)-b‖+‖u•i‖:=nAl _ _
     _ < z/2+z/2:=by linarith
     _=z:=by ring
  have qe:g.symm (a.symm (b+Pker (y-b)))=q:=(by rw[vk,a.left_inv u1.2.1,g.left_inv u1.1]);have qv:d y=j.j q+u•j.v q:=(by dsimp only[d];rw[qe,qy]);exact⟨qk,vk,qy,by rw[V,qv]⟩
 have z3:∀t∈dW∩Bq,∀s∈dW∩Bq,∀x∈Icc (-k) k,∀v∈Icc (-k) k,
   c t x=c s v->t=s/\x=v:=by
  intro t y5 s y4 x qn v qm vm;obtain⟨qb,vg,vj,vb⟩:=u0 t y5 x qn;obtain⟨qa,vf,vi,va⟩:=u0 s y4 v qm;have hb:a (g t)+x•i∈f0.source :=(F (o (bsb (half_lt_self c0).le qb)).1).1;have ha:a (g s)+v•i∈f0.source :=(F (o (bsb (half_lt_self c0).le qa)).1).1;have hq:a (g t)+x•i=a (g s)+v•i :=f0.injOn hb ha (by rw[vb,va,vm]);have qo:x=v:=(by rw[<-vj,hq,vi]);have p2:a (g t)=a (g s):=(by rw[<-vg,hq,vf]);have qq:t=s:=(by have vl:=a.injOn y5.2.2.1 y4.2.2.1 p2;exact g.injOn y5.2.1 y4.2.1 vl);exact⟨qq,qo⟩
 have y0:∀p∈Vq,∃q∈dW∩Bq,∃u∈Ioo (-k) k,c q u=p:=(by intro p qx;rcases qx.2.2 with ⟨y,qw,ql⟩;have W:=o (bsb (half_lt_self c0).le qw.1);let yk:O n:=b+Pker (y-b);have r:yk∈a.target:=W.2.2.2;let q:M:=g.symm (a.symm yk);let u:J:=L (y-b);have qd:q∈g.source:=g.map_target (l yk r).1;have qj:g q=a.symm yk:=g.right_inv (l yk r).1;have p2:g q∈a.source:=(by rw[qj];exact a.map_target r);have qt:a (g q)=yk:=(by rw[qj,a.right_inv r]);have qr:q∈dW:=(by have h1:=(l yk r).2;have vh:L (yk-b)=0:=(by have vc:yk-b=Pker (y-b):=(by dsimp only[yk];abel);rw[vc,vo]);rw[vh] at h1;exact sub_eq_zero.mp h1);have qs:q∈Bq:=⟨qd,p2,by rw[Set.mem_preimage,qt];exact qw.2.1⟩;have qc:u∈Ioo (-k) k:=abs_lt.mp qw.2.2;have v0:c q u∈g.source:=hl (d y) W.2.1;have w0:g (c q u)∈a.source:=W.2.2.1;have z9:a (g (c q u))=a (g p):=(by rw[<-V y];exact ql);have hw:g (c q u)=g p:=a.injOn w0 qx.2.1 z9;exact⟨q,⟨qr,qs⟩,u,qc,g.injOn v0 qx.1 hw⟩);exact⟨Bq,k,Vq,z5,z0,f1,z6,z4,y9,z3,y0⟩
structure CD (ctx:GC n M) (R:RM ctx) (ε:J) where
 η:J
 δ₀:J
 u_solve:({p:M|ctx.w p=ε}:Set M)->J->J
 hη_pos:0 < η
 hδ₀_pos:0 < δ₀
 hδ₀_lt:δ₀ < ε/2
 hΨ_in:∀q∈({p:M|ctx.w p=ε}:Set M),∀u∈Icc (-η) η,ctx.j q+u•ctx.v q∈R.U_M
 hstrict:∀q∈({p:M|ctx.w p=ε}:Set M),StrictMonoOn (fun u=>ctx.w (R.projM (ctx.j q+u•ctx.v q))) (Icc (-η) η)
 hinj:∀q₁∈({p:M|ctx.w p=ε}:Set M),∀q₂∈({p:M|ctx.w p=ε}:Set M),∀u₁∈Icc (-η) η,∀u₂∈Icc (-η) η,R.projM (ctx.j q₁+u₁•ctx.v q₁)=R.projM (ctx.j q₂+u₂•ctx.v q₂)->q₁=q₂/\u₁=u₂
 hsurj:∀p:M,|ctx.w p-ε| < δ₀->∃q∈({p:M|ctx.w p=ε}:Set M),∃u∈Ioo (-η/2) (η/2),R.projM (ctx.j q+u•ctx.v q)=p
 hu_cont:ContinuousOn (fun z:({p:M|ctx.w p=ε}:Set M)×J=>u_solve z.1 z.2) (Set.univ×ˢIcc (-δ₀) δ₀)
 hu_prop:∀q:({p:M|ctx.w p=ε}:Set M),∀r∈Icc (-δ₀) δ₀,u_solve q r∈Ioo (-η/2) (η/2)/\ctx.w (R.projM (ctx.j q.1+u_solve q r•ctx.v q.1))=ε+r
 hu_zero:∀q:({p:M|ctx.w p=ε}:Set M),u_solve q 0=0
lemma w9 (b:GC n M)(R:RM b){X:J}(hd:0 < X)(xf:2*X<=b.z) :
  Ne0 (CD b R X):=by
 let V:Set M:={p:M|b.w p=X};let d:M->J->M:=fun q u=>R.projM (b.j q+u•b.v q);have p2:∀e∈V,∀g > 0,X<=b.u e->∃ (Bq:Set M) (U:J) (Vq:Set M),iO Bq/\e∈Bq/\0 < U/\U<=g/\iO Vq/\e∈Vq/\(∀j∈V∩Bq,∀s∈V∩Bq,∀o∈Icc (-U) U,∀l∈Icc (-U) U,d j o=d s l->j=s/\o=l)/\(∀p∈Vq,∃q∈V∩Bq,∃u∈Ioo (-U) U,d q u=p) :=fun e i _ vj hX=>w8 b R hd vj i hX;rcases R with ⟨ws,_,k,f0,wp,_,_,_,_,f2,h5,_,_,T,z4⟩;have ha:IsClosed V:=isClosed_eq b.o cc0;have t0:ICp V:=ha.isCompact;have hh:∀q∈V,X<=b.u q:=fun q hq=>(by change b.w q=X at hq;have h1:b.w q<=2*b.z:=(by linarith [b.k]);have h2:=b.l q h1;linarith)
 have hv:∃g:J,0 < g/\(∀q∈V,∀u∈Icc (-g) g,b.j q+u•b.v q∈ws)/\(∀q∈V,∀u∈Icc (-g) g,
    X/2<=fderiv J (b.w∘k) (b.j q+u•b.v q) (b.v q)):=by
  have p1:∀e∈V,∃ (Wq:Set M) (U:J),iO Wq/\e∈Wq/\0 < U/\∀q∈Wq,∀u∈Icc (-U) U,b.j q+u•b.v q∈ws/\
     X/2<=fderiv J (b.w∘k) (b.j q+u•b.v q) (b.v q):=by
   intro e i;let G:M×J->O b.N:=fun p=>b.j p.1+p.2•b.v p.1;have p0:Continuous G :=(b.b.continuous.comp cf1).add (cf2.smul (b.p.comp cf1));have wq:G (e,0)=b.j e:=(by simp[G]);have vd:G⁻¹' ws∈𝓝 (e,(0:J)) :=p0.continuousAt.preimage_mem_nhds (by rw[wq];exact f0.mem_nhds (wp ⟨e,rfl⟩));have qj:CA (fun x=>fderiv J (b.w∘k) x) (b.j e) :=((T.contDiffAt (f0.mem_nhds (wp ⟨e,rfl⟩))).fderiv_right (m:=1) (by norm_num)).continuousAt;have hx:CA (fun p:M×J=>fderiv J (b.w∘k) (G p) (b.v p.1)) (e,(0:J)) :=(ContinuousAt.comp (f:=G) (by rw[wq];exact qj) p0.continuousAt).clm_apply (b.p.continuousAt.comp continuousAt_fst);have wc:X/2 < fderiv J (b.w∘k) (G (e,0)) (b.v e):=(by rw[wq,z4 e];linarith [hh e i]);have hg:{p:M×J|X/2 < fderiv J (b.w∘k) (G p) (b.v p.1)}∈𝓝 (e,(0:J)) :=hx.eventually (lt_mem_nhds wc);rw[nhds_prod_eq,mem_prod_iff] at vd hg;obtain⟨A1,xq,B1,xo,vh⟩:=vd;obtain⟨A2,xp,B2,xn,vg⟩:=hg;obtain⟨Wq,qy,qk,qi⟩:=mem_nhds_iff.mp (inter_mem xq xp);obtain⟨xh,wu,qf⟩:=Metric.mem_nhds_iff.mp (inter_mem xo xn);refine⟨Wq,xh/2,qk,qi,half_pos wu,fun q hq u hu=>?_⟩;have vw:u∈B1∩B2:=qf (by rw[mmb,Real.dist_eq,sZ,abs_lt];constructor <;> linarith [hu.1,hu.2]);have vx:q∈A1∩A2:=qy hq;exact⟨vh (a:=(q,u)) ⟨vx.1,vw.1⟩,le_of_lt (vg (a:=(q,u)) ⟨vx.2,vw.2⟩)⟩
  by_cases v:V.Nonempty
  . obtain⟨hk,u0⟩:=t0.elim_finite_subcover (fun q:V=>cc (p1 q.1 q.2)) (fun q=>(ccs (ccs (p1 q.1 q.2))).1) (fun q hq=>miU.mpr ⟨⟨q,hq⟩,(ccs (ccs (p1 q hq))).2.1⟩);obtain⟨e,i⟩:=v;have u1:hk.Nonempty:=(by rcases miU2.mp (u0 i) with ⟨q,xl,_⟩;exact⟨q,xl⟩);let g:J:=hk.inf' u1 (fun q=>cc (ccs (p1 q.1 q.2)));have F:0 < g:=(lt_inf'_iff u1).mpr fun q _ =>(ccs (ccs (p1 q.1 q.2))).2.2.1;refine⟨g,F,fun q hq u hu=>?_,fun q hq u hu=>?_⟩
    . rcases miU2.mp (u0 hq) with ⟨q',vf,wn⟩;have vi:=inf'_le (f:=fun r:V=>cc (ccs (p1 r.1 r.2))) vf;exact ((ccs (ccs (p1 q'.1 q'.2))).2.2.2 q wn u ⟨by linarith [hu.1],by linarith [hu.2]⟩).1
    . rcases miU2.mp (u0 hq) with ⟨q',vf,wn⟩;have vi:=inf'_le (f:=fun r:V=>cc (ccs (p1 r.1 r.2))) vf;exact ((ccs (ccs (p1 q'.1 q'.2))).2.2.2 q wn u ⟨by linarith [hu.1],by linarith [hu.2]⟩).2
  . exact⟨1,one_pos,fun q hq=>(v ⟨q,hq⟩).elim,fun q hq=>(v ⟨q,hq⟩).elim⟩
 obtain⟨g,F,W,L⟩:=hv;have i0:∀e∈V,∃ (Bq:Set M) (U:J) (Vq:Set M),iO Bq/\e∈Bq/\0 < U/\U<=g/\iO Vq/\e∈Vq/\(∀j∈V∩Bq,∀s∈V∩Bq,∀o∈Icc (-U) U,∀l∈Icc (-U) U,d j o=d s l->j=s/\o=l)/\(∀p∈Vq,∃q∈V∩Bq,∃u∈Ioo (-U) U,d q u=p) :=fun e i=>p2 e i g F (hh e i)
 have z5:∃η:J,0 < η/\η<=g/\(∀j∈V,∀s∈V,∀o∈Icc (-η) η,∀l∈Icc (-η) η,d j o=d s l->j=s/\o=l)/\∃c0:Set M,iO c0/\V⊆c0/\
    ∀p∈c0,∃q∈V,∃u∈Ioo (-η/2) (η/2),d q u=p:=by
  have Q:∀z:V×V,∃ (A1 A2:Set M) (z1:J),iO A1/\iO A2/\z.1.1∈A1/\z.2.1∈A2/\0 < z1/\z1<=g/\∀j∈V∩A1,∀s∈V∩A2,∀o∈Icc (-z1) z1,∀l∈Icc (-z1) z1,
     d j o=d s l->j=s/\o=l:=by
   rintro⟨⟨j,y7⟩,⟨s,z8⟩⟩
   by_cases qq:j=s
   . subst qq;obtain⟨Bq,U,_,z3,vc,z2,P,_,_,wz,_⟩:=i0 j y7;exact⟨Bq,Bq,U,z3,z3,vc,vc,z2,P,wz⟩
   . obtain⟨U1,U2,qn,qm,vm,vk,wh⟩:=t2_separation qq;have h7:∀q∈V,CA (fun p:M×J=>d p.1 p.2) (q,(0:J)):=fun q _=>(by have p0:Continuous (fun p:M×J=>b.j p.1+p.2•b.v p.1) :=(b.b.continuous.comp cf1).add (cf2.smul (b.p.comp cf1));have h0:b.j q+(0:J)•b.v q=b.j q:=(by simp);exact ContinuousAt.comp (f:=fun p:M×J=>b.j p.1+p.2•b.v p.1) (by rw[h0];exact f2.continuousAt (f0.mem_nhds (wp ⟨q,rfl⟩))) p0.continuousAt)
     have vv:∀q,d q 0=q:=fun q=>by simp[d,h5]
     have h1:=(h7 j y7).preimage_mem_nhds (by rw[vv];exact qn.mem_nhds vm);have h2:=(h7 s z8).preimage_mem_nhds (by rw[vv];exact qm.mem_nhds vk);rw[nhds_prod_eq,mem_prod_iff] at h1 h2;obtain⟨A1',xd,B1',xb,vh⟩:=h1;obtain⟨A2',xc,B2',xa,vg⟩:=h2;obtain⟨A1,vb,qp,vn⟩:=mem_nhds_iff.mp xd;obtain⟨A2,va,qo,vl⟩:=mem_nhds_iff.mp xc;obtain⟨r1,xk,qt⟩:=Metric.mem_nhds_iff.mp xb;obtain⟨r2,xj,qs⟩:=Metric.mem_nhds_iff.mp xa;let z1:J:=min g (min (r1/2) (r2/2));refine⟨A1,A2,z1,qp,qo,vn,vl,lt_min F (lt_min (half_pos xk) (half_pos xj)),min_le_left _ _,fun vu wg vs wf o y5 l y4 wx=>?_⟩;have vr:d vu o∈U1:=vh (a:=(vu,o)) ⟨vb wg.2,qt (by rw[mmb,Real.dist_eq,sZ,abs_lt];have vi:z1<=r1/2:=(min_le_right _ _).trans (min_le_left _ _);constructor <;> linarith [y5.1,y5.2])⟩;have vq:d vs l∈U2:=vg (a:=(vs,l)) ⟨va wf.2,qs (by rw[mmb,Real.dist_eq,sZ,abs_lt];have vi:z1<=r2/2:=(min_le_right _ _).trans (min_le_right _ _);constructor <;> linarith [y4.1,y4.2])⟩;exact (Set.disjoint_left.mp wh vr (wx ▸ vq)).elim
  by_cases v:V.Nonempty
  . have:CompactSpace V:=ick.mp t0;obtain⟨hk,u0⟩:=isCompact_univ.elim_finite_subcover (fun z:V×V=>(val⁻¹' cc (Q z)) ×ˢ (val⁻¹' cc (ccs (Q z)))) (fun z=>((ccs (ccs (ccs (Q z)))).1.preimage csv).prod ((ccs (ccs (ccs (Q z)))).2.1.preimage csv)) (fun z _=>miU.mpr ⟨z,⟨(ccs (ccs (ccs (Q z)))).2.2.1,(ccs (ccs (ccs (Q z)))).2.2.2.1⟩⟩);obtain⟨e,i⟩:=v;have u1:hk.Nonempty:=(by rcases miU2.mp (u0 (smu (⟨e,i⟩,⟨e,i⟩))) with ⟨z,wj,_⟩;exact⟨z,wj⟩);let η:J:=hk.inf' u1 (fun z=>cc (ccs (ccs (Q z))));have h4:0 < η:=(lt_inf'_iff u1).mpr fun z _ =>(ccs (ccs (ccs (Q z)))).2.2.2.2.1;have qd:η<=g:=(by obtain⟨wt,wb⟩:=u1;exact (inf'_le (f:=fun z:V×V=>cc (ccs (ccs (Q z)))) wb).trans (ccs (ccs (ccs (Q wt)))).2.2.2.2.2.1)
    have y3:∀j∈V,∀s∈V,∀o∈Icc (-η) η,∀l∈Icc (-η) η,
      d j o=d s l->j=s/\o=l:=by
     intro j y7 s z8 o y5 l y4 qq;rcases miU2.mp (u0 (smu (⟨j,y7⟩,⟨s,z8⟩))) with ⟨z,wj,vy⟩;have vi:=inf'_le (f:=fun w:V×V=>cc (ccs (ccs (Q w)))) wj
     exact (ccs (ccs (ccs (Q z)))).2.2.2.2.2.2
      j ⟨y7,vy.1⟩ s ⟨z8,vy.2⟩ o ⟨by linarith [y5.1],by linarith [y5.2]⟩
      l ⟨by linarith [y4.1],by linarith [y4.2]⟩ qq
    have w0:∀e∈V,∃Vq:Set M,iO Vq/\e∈Vq/\
      ∀p∈Vq,∃q∈V,∃u∈Ioo (-η/2) (η/2),d q u=p:=by
     intro e i;obtain⟨Bq,U,Vq0,_,_,z2,P,qc,qa,_,wd⟩:=i0 e i;let Vq:Set M:=Vq0∩{p:M | |b.w p-X| < (X/2)*(η/2)};have ql:iO Vq:=qc.inter (isOpen_lt (continuous_abs.comp (b.o.sub cc0)) cc0);refine⟨Vq,ql,⟨qa,by change |b.w e-X| < _;rw[show b.w e=X from i,sS,abs_zero];positivity⟩,fun p ⟨wo,wv⟩=>?_⟩;obtain⟨q,⟨hl,_⟩,u,h6,xe⟩:=wd p wo;refine⟨q,hl,u,?_,xe⟩
     have f1:∀t∈Icc (-g) g,HD (fun τ=>b.w (d q τ))
       (fderiv J (b.w∘k) (b.j q+t•b.v q) (b.v q)) t:=fun t ht=>by
      have y9:DA J (b.w∘k) (b.j q+t•b.v q) :=(T.contDiffAt (f0.mem_nhds (W q hl t ht))).differentiableAt (by simp);have y8:HD (fun τ:J=>b.j q+τ•b.v q) (b.v q) t:=(by have:=((hasDerivAt_id t).smul_const (b.v q)).const_add (b.j q);rwa[os] at this);exact y9.hasFDerivAt.comp_hasDerivAt t y8
     have vp:(X/2)*|u|<=|b.w (d q u)-X|:=by
      have h0:b.w (d q 0)=X:=(by dsimp only[d];rw[zs,az,h5];exact hl)
      by_cases wk:0<=u
      . by_cases z6:0 < u
        . obtain⟨c,hc,z0⟩:=exists_hasDerivAt_eq_slope (fun τ=>b.w (d q τ)) (fun τ=>fderiv J (b.w∘k) (b.j q+τ•b.v q) (b.v q)) z6 (fun τ Z=>(f1 τ ⟨by linarith [Z.1],by linarith [Z.2,h6.2,P]⟩).continuousAt.continuousWithinAt) (fun τ Z=>f1 τ ⟨by linarith [Z.1],by linarith [Z.2,h6.2,P]⟩);have ho:X/2<=fderiv J (b.w∘k) (b.j q+c•b.v q) (b.v q) :=L q hl c ⟨by linarith [hc.1],by linarith [hc.2,h6.2,P]⟩;rw[h0,sZ] at z0;have r0:(X/2)*u<=b.w (d q u)-X:=(by have:=(le_div_iff₀ z6).mp (z0 ▸ ho);linarith);rw[abs_of_nonneg wk];exact r0.trans (le_abs_self _)
        . have y6:u=0:=lA (not_lt.mp z6) wk;rw[y6,abs_zero,mZ];exact abs_nonneg _
      . have qe:u < 0:=not_le.mp wk;obtain⟨c,hc,z0⟩:=exists_hasDerivAt_eq_slope (fun τ=>b.w (d q τ)) (fun τ=>fderiv J (b.w∘k) (b.j q+τ•b.v q) (b.v q)) qe (fun τ Z=>(f1 τ ⟨by linarith [Z.1,h6.1,P],by linarith [Z.2]⟩).continuousAt.continuousWithinAt) (fun τ Z=>f1 τ ⟨by linarith [Z.1,h6.1,P],by linarith [Z.2]⟩);have ho:X/2<=fderiv J (b.w∘k) (b.j q+c•b.v q) (b.v q) :=L q hl c ⟨by linarith [hc.1,h6.1,P],by linarith [hc.2]⟩;rw[h0] at z0;have r0:(X/2)*(-u)<=X-b.w (d q u):=(by have ww:0 < 0-u:=(by linarith);have:=(le_div_iff₀ ww).mp (z0 ▸ ho);linarith);rw[abs_of_neg qe]
        calc (X/2)*(-u)<=X-b.w (d q u):=r0
          _=-(b.w (d q u)-X):=by ring
          _<=|b.w (d q u)-X|:=neg_le_abs _
     rw[xe] at vp;change |b.w p-X| < (X/2)*(η/2) at wv;have xm:|u| < η/2:=(by nlinarith [hd]);have vz:=abs_lt.mp xm;exact⟨by linarith [vz.1],vz.2⟩
    let c0:Set M:=⋃ (e:M) (i:e∈V),cc (w0 e i)
    refine⟨η,h4,qd,y3,c0,isOpen_iUnion fun e=>isOpen_iUnion fun i=>(ccs (w0 e i)).1,fun q hq=>miU2.mpr ⟨q,hq,(ccs (w0 q hq)).2.1⟩,
     fun p hp=>by
      rcases miU2.mp hp with ⟨e,i,wo⟩;exact (ccs (w0 e i)).2.2 p wo⟩
  . refine⟨g,F,le_rfl,fun q hq=>(v ⟨q,hq⟩).elim,∅,isOpen_empty,fun q hq=>(v ⟨q,hq⟩).elim,fun _ h=>h.elim⟩
 obtain⟨η,h4,qd,y3,c0,qz,wi,hj⟩:=z5
 have hf:∀q∈V,StrictMonoOn (fun u=>b.w (d q u)) (Icc (-η) η):=by
  intro q hq
  have f1:∀t∈Icc (-η) η,HD (fun τ=>b.w (d q τ))
    (fderiv J (b.w∘k) (b.j q+t•b.v q) (b.v q)) t:=fun t ht=>by
   have wl:t∈Icc (-g) g:=⟨by linarith [ht.1],by linarith [ht.2]⟩;have y9:DA J (b.w∘k) (b.j q+t•b.v q) :=(T.contDiffAt (f0.mem_nhds (W q hq t wl))).differentiableAt (by simp);have y8:HD (fun τ:J=>b.j q+τ•b.v q) (b.v q) t:=(by have:=((hasDerivAt_id t).smul_const (b.v q)).const_add (b.j q);rwa[os] at this);exact y9.hasFDerivAt.comp_hasDerivAt t y8
  exact strictMonoOn_of_deriv_pos (convex_Icc (-η) η) (fun t ht=>(f1 t ht).continuousAt.continuousWithinAt) (fun t ht=>by
    have wm:t∈Icc (-η) η:=interior_subset ht;rw[(f1 t wm).deriv];have ho:=L q hq t ⟨by linarith [wm.1],by linarith [wm.2]⟩;linarith)
 have hw:∃z7:J,0 < z7/\∀p:M,|b.w p-X| < z7->p∈c0:=by
  by_cases hK:(c0ᶜ:Set M).Nonempty
  . obtain⟨pm,qw,qv⟩:=qz.isClosed_compl.isCompact.exists_isMinOn hK (continuous_abs.comp (b.o.sub cc0)).continuousOn;have qu:0 < |b.w pm-X|:=abs_pos.mpr fun h0 =>qw (wi (sub_eq_zero.mp h0));refine⟨|b.w pm-X|,qu,fun p hp=>?_⟩
    by_contra hnot;have vi:|b.w pm-X|<=|b.w p-X|:=qv hnot;linarith
  . exact⟨1,one_pos,fun p _=>by by_contra h;exact hK ⟨p,h⟩⟩
 obtain⟨z7,z9,y0⟩:=hw;let Y:J:=min z7 (min (X/4) ((X/2)*(η/4)));have v0:0 < Y:=lt_min z9 (lt_min (by positivity) (by positivity));have y1:Y < X/2:=lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
 have hb:∀q∈V,b.w (d q (-η/2)) < X-Y/\X+Y < b.w (d q (η/2)):=by
  intro q hq
  have f1:∀t∈Icc (-η) η,HD (fun τ=>b.w (d q τ))
    (fderiv J (b.w∘k) (b.j q+t•b.v q) (b.v q)) t:=fun t ht=>by
   have wl:t∈Icc (-g) g:=⟨by linarith [ht.1],by linarith [ht.2]⟩;have y9:DA J (b.w∘k) (b.j q+t•b.v q) :=(T.contDiffAt (f0.mem_nhds (W q hq t wl))).differentiableAt (by simp);have y8:HD (fun τ:J=>b.j q+τ•b.v q) (b.v q) t:=(by have:=((hasDerivAt_id t).smul_const (b.v q)).const_add (b.j q);rwa[os] at this);exact y9.hasFDerivAt.comp_hasDerivAt t y8
  have h0:b.w (d q 0)=X:=(by dsimp only[d];rw[zs,az,h5];exact hq);have xg:Y<=(X/2)*(η/4):=(min_le_right _ _).trans (min_le_right _ _);constructor
  . obtain⟨c,hc,z0⟩:=exists_hasDerivAt_eq_slope (fun τ=>b.w (d q τ)) (fun τ=>fderiv J (b.w∘k) (b.j q+τ•b.v q) (b.v q)) (by linarith : -η/2 < 0) (fun τ Z=>(f1 τ ⟨by linarith [Z.1],by linarith [Z.2]⟩).continuousAt.continuousWithinAt) (fun τ Z=>f1 τ ⟨by linarith [Z.1],by linarith [Z.2]⟩);have ho:=L q hq c ⟨by linarith [hc.1],by linarith [hc.2]⟩;rw[h0] at z0;have h1:=(le_div_iff₀ (by linarith : (0:J) < 0-(-η/2))).mp (z0 ▸ ho);nlinarith
  . obtain⟨c,hc,z0⟩:=exists_hasDerivAt_eq_slope (fun τ=>b.w (d q τ)) (fun τ=>fderiv J (b.w∘k) (b.j q+τ•b.v q) (b.v q)) (half_pos h4) (fun τ Z=>(f1 τ ⟨by linarith [Z.1],by linarith [Z.2]⟩).continuousAt.continuousWithinAt) (fun τ Z=>f1 τ ⟨by linarith [Z.1],by linarith [Z.2]⟩);have ho:=L q hq c ⟨by linarith [hc.1],by linarith [hc.2]⟩;rw[h0] at z0;have h1:=(le_div_iff₀ (by linarith : (0:J) < η/2-0)).mp (z0 ▸ ho);nlinarith
 by_cases v:V.Nonempty
 . let Ihalf:Set J:=Icc (-η/2) (η/2);have:CompactSpace V:=ick.mp t0;have:CompactSpace Ihalf:=ick.mp isCompact_Icc;obtain⟨qr,qh⟩:=v;have:Ne0 (V×Ihalf):=⟨(⟨qr,qh⟩,⟨0,by constructor <;> linarith⟩)⟩;let Θ:V×Ihalf->V×J:=fun p=>(p.1,b.w (d p.1.1 p.2.1)-X);have qg:Continuous Θ :=cf1.prodMk ((b.o.comp_continuousOn f2).comp_continuous ((b.b.continuous.comp (cc1 cf1)).add ((cc1 cf2).smul (b.p.comp (cc1 cf1)))) (fun p=>W p.1.1 p.1.2 p.2.1 ⟨by linarith [p.2.2.1],by linarith [p.2.2.2]⟩) |>.sub cc0);have i1:Function.Injective Θ:=(by rintro⟨j,o⟩ ⟨s,l⟩ h;have hq:j=s:=ca Prod.fst h;subst hq;have wa:b.w (d j.1 o.1)=b.w (d j.1 l.1):=sub_left_inj.mp (ca Prod.snd h);have hu:o.1=l.1:=(hf j.1 j.2).injOn ⟨by linarith [o.2.1],by linarith [o.2.2]⟩ ⟨by linarith [l.2.1],by linarith [l.2.2]⟩ wa;exact Prod.ext rfl (se hu));have i2:Topology.IsClosedEmbedding Θ:=qg.isClosedEmbedding i1;have y2:Set.univ×ˢIcc (-Y) Y⊆sRg Θ:=(by rintro⟨q,r⟩ ⟨_,hr⟩;have qx:ContinuousOn (fun u=>b.w (d q.1 u)-X) Ihalf :=((b.o.comp_continuousOn f2).comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) (fun u hu=>W q.1 q.2 u ⟨by linarith [hu.1],by linarith [hu.2]⟩)).sub continuousOn_const;have vo:-η/2<=η/2:=(by linarith);have ⟨hlo,hhi⟩:=hb q.1 q.2;have we:r∈Icc (b.w (d q.1 (-η/2))-X) (b.w (d q.1 (η/2))-X) :=⟨by linarith [hr.1],by linarith [hr.2]⟩;obtain⟨u,xi,y6⟩:=intermediate_value_Icc vo qx we;exact⟨(q,⟨u,xi⟩),Prod.ext rfl y6⟩);let h3:V->J->J:=fun q r=>(Function.invFun Θ (q,r)).2.1;have x9:ContinuousOn (fun z:V×J=>h3 z.1 z.2) (Set.univ×ˢIcc (-Y) Y):=(by have qb:ContinuousOn (Function.invFun Θ) (sRg Θ):=(by rw[continuousOn_iff_continuous_domRestrict];have qq:(sRg Θ).domRestrict (Function.invFun Θ)=i2.toHomeomorph.symm:=(by funext ⟨y,hy⟩;rcases hy with ⟨x,rfl⟩;change Function.invFun Θ (Θ x)=i2.toHomeomorph.symm (i2.toHomeomorph x);rw[leftInverse_invFun i1,Homeomorph.symm_apply_apply]);rw[qq];exact i2.toHomeomorph.symm.continuous);exact ((cc1 cf2).comp_continuousOn (qb.mono y2)));refine⟨⟨η,Y,h3,h4,v0,y1,fun q hq u hu=>W q hq u ⟨by linarith [hu.1],by linarith [hu.2]⟩,hf,y3,fun p hp=>hj p (y0 p (lt_of_lt_of_le hp (min_le_left _ _))),x9,fun q r hr=>?_,fun q=>?_⟩⟩
   . rcases y2 (a:=(q,r)) ⟨smu q,hr⟩ with ⟨⟨q',u'⟩,wr⟩;have wy:Function.invFun Θ (q,r)=(q',u'):=(by rw[<-wr,leftInverse_invFun i1]);have xs:q'=q:=ca Prod.fst wr;subst q';have ve:b.w (d q.1 u'.1)=X+r:=(by have:=ca Prod.snd wr;dsimp only[Θ] at this;linarith);have y6:h3 q r=u'.1:=(by dsimp only[h3];rw[wy]);rw[y6];have ⟨hlo,hhi⟩:=hb q.1 q.2;refine⟨⟨?_,?_⟩,ve⟩
     . apply lt_of_le_of_ne u'.2.1;intro h0;rw[<-h0] at ve;linarith [hr.1]
     . apply lt_of_le_of_ne u'.2.2;intro h0;rw[h0] at ve;linarith [hr.2]
   . have h0:Θ (q,⟨0,by constructor <;> linarith⟩)=(q,0) :=Prod.ext rfl (by dsimp only[Θ,d];rw[zs,az,h5,show b.w q.1=X from q.2,sS]);dsimp only[h3];rw[<-h0,leftInverse_invFun i1]
 . refine⟨⟨η,Y,fun _ _=>0,h4,v0,y1,fun q hq=>(v ⟨q,hq⟩).elim,fun q hq=>(v ⟨q,hq⟩).elim,fun q hq=>(v ⟨q,hq⟩).elim,fun p hp=>hj p (y0 p (lt_of_lt_of_le hp (min_le_left _ _))),continuousOn_const,fun q=>(v ⟨q.1,q.2⟩).elim,fun q=>(v ⟨q.1,q.2⟩).elim⟩⟩
end CollarAndW
section WAndCollar
variable {n:ℕ} {M:Type} [TS M] [T2Space M]
 [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M]
lemma x1 {X Y:Type*}[TS X][TS Y]{b a:Set X}(d:IsClosed b)(c:IsClosed a)(i:b∪a=Set.univ){f:X->Y}(g:ContinuousOn f b)(e:ContinuousOn f a) :
  Continuous f:=by
 rw[continuous_iff_isClosed];intro C l
 have k:f⁻¹' C=(b∩f⁻¹' C)∪(a∩f⁻¹' C):=by
  ext x;constructor
  . intro j;have h:x∈b∪a:=(by rw[i];trivial);rcases h with o | n
    . exact Or.inl ⟨o,j⟩
    . exact Or.inr ⟨n,j⟩
  . rintro (⟨_,j⟩ | ⟨_,j⟩) <;> exact j
 rw[k];exact (g.preimage_isClosed_of_isClosed d l).union (e.preimage_isClosed_of_isClosed c l)
lemma x2 (g:GC n M)(R:RM g){W:J}(C:CD g R W)(v:({p:M|g.w p=W}:Set M).Nonempty) :
  let w:Set M:={p:M|g.w p=W};let e:M->J->M:=fun q u=>R.projM (g.j q+u•g.v q);let j:Set M:={p:M | |g.w p-W| < C.δ₀}
  ∃ (r:M->w) (u_of:M->J),ContinuousOn r j/\ContinuousOn u_of j/\(∀p∈j,u_of p∈Icc (-C.η/2) (C.η/2)/\e (r p).1 (u_of p)=p)/\
   (∀q:w,r q.1=q/\u_of q.1=0):=by
 rcases R with ⟨c0,_,Y,_,_,_,_,_,_,i,l,_,_,_,_⟩;rcases C with ⟨η,X,_,P,_,_,t,_,U,F,_,_,_⟩;intro w e j;have o:ICp w:=(isClosed_eq g.o cc0).isCompact;let Ihalf:Set J:=Icc (-η/2) (η/2);have:CompactSpace w:=ick.mp o;have:CompactSpace Ihalf:=ick.mp isCompact_Icc;obtain⟨Q,G⟩:=v;have:Ne0 (w×Ihalf):=⟨(⟨Q,G⟩,⟨0,by constructor <;> linarith⟩)⟩;let a:w×Ihalf->M:=fun z=>e z.1.1 z.2.1;have k:Continuous a :=i.comp_continuous ((g.b.continuous.comp (cc1 cf1)).add ((cc1 cf2).smul (g.p.comp (cc1 cf1)))) (fun z=>t z.1.1 z.1.2 z.2.1 ⟨by linarith [z.2.2.1],by linarith [z.2.2.2]⟩)
 have b:Function.Injective a:=by
  rintro⟨⟨q₁,hq₁⟩,⟨u₁,hu₁⟩⟩ ⟨⟨q₂,hq₂⟩,⟨u₂,hu₂⟩⟩ L
  obtain⟨hq,hu⟩:=U q₁ hq₁ q₂ hq₂ u₁ ⟨by linarith [hu₁.1],by linarith [hu₁.2]⟩
   u₂ ⟨by linarith [hu₂.1],by linarith [hu₂.2]⟩ L
  exact Prod.ext (se hq) (se hu)
 have c:Topology.IsClosedEmbedding a:=k.isClosedEmbedding b;have h:j⊆sRg a:=fun p hp=>(by obtain⟨q,T,u,hu,Z⟩:=F p hp;exact⟨(⟨q,T⟩,⟨u,hu.1.le,hu.2.le⟩),Z⟩);let d:M->w×Ihalf:=Function.invFun a;have f:ContinuousOn d (sRg a):=(by rw[continuousOn_iff_continuous_domRestrict];have L:(sRg a).domRestrict d=c.toHomeomorph.symm:=(by funext ⟨y,hy⟩;rcases hy with ⟨x,rfl⟩;change Function.invFun a (a x)=c.toHomeomorph.symm (c.toHomeomorph x);rw[leftInverse_invFun b,Homeomorph.symm_apply_apply]);rw[L];exact c.toHomeomorph.symm.continuous);refine⟨fun p=>(d p).1,fun p=>(d p).2.1,cf1.comp_continuousOn (f.mono h),(cc1 cf2).comp_continuousOn (f.mono h),fun p hp=>?_,fun q=>?_⟩
 . rcases h hp with ⟨⟨q',u'⟩,V⟩;have s:d p=(q',u'):=(by rw[<-V];exact leftInverse_invFun b _);dsimp;rw[s];exact⟨u'.2,V⟩
 . have h0:a (q,⟨0,by constructor <;> linarith⟩)=q.1:=(by dsimp only[a,e];rw[zs,az,l]);have s:d q.1=(q,⟨0,by constructor <;> linarith⟩):=(by rw[<-h0];exact leftInverse_invFun b _);dsimp;rw[s];exact⟨rfl,rfl⟩
lemma x3 (b:GC n M)(R:RM b){Z:J}(C:CD b R Z)(qm:0 < Z)(xp:2*Z<=b.z)(hv:({p:M|b.w p=Z}:Set M).Nonempty) :
  let W:Set M:={p:M|Z<=b.w p};let dW:Set M:={p:M|b.w p=Z};let i1:Set M:={p:M|b.w p < Z+C.δ₀};let T:Set M:={p:M|Z-C.δ₀ < b.w p}
  Ne0 (Hq0 T W)/\
  Ne0 (Hq0 (i1∩T:Set M) dW)/\
  (∀i,MF Q0 ((SC W).H i))/\
  (∀i,b.N < i->SS ((SC W).H i))/\
  ∑i∈frg (b.N+1),(-1:ℤ)^i*(finrank Q0 ((SC W).H i):ℤ)=0:=by
 obtain⟨l,P,h4,z1,X,y5⟩:=x2 b R C hv;rcases R with ⟨z7,wp,c,h6,vl,wh,_,wg,vp,o,j,p1,_,i2,y3⟩;rcases C with ⟨η,f0,_,wy,vy,wc,vn,h3,yb,xs,_,_,_⟩;intro W dW i1 T;let e:M->J->M:=fun q u=>c (b.j q+u•b.v q);let y2:Set M:={p:M | |b.w p-Z| < f0};have z3:i1∩T=y2:=(by ext p;simp only[mIn,i1,T,y2,mOp,abs_lt];constructor <;> intro⟨h1,h2⟩ <;> constructor <;> linarith)
 have f1:∀q:dW,∀u∈Icc (-η/2) (η/2),∀t∈Icc (0:J) 1,b.j q.1+((1-t)*u)•b.v q.1∈z7/\(0<=u->Z<=b.w (e q.1 ((1-t)*u))/\b.w (e q.1 ((1-t)*u))<=b.w (e q.1 u))/\
   (u<=0->b.w (e q.1 u)<=b.w (e q.1 ((1-t)*u))/\b.w (e q.1 ((1-t)*u))<=Z):=by
  intro q u hu t ht;have wr:0<=1-t:=(by linarith [ht.2]);have xl:1-t<=1:=(by linarith [ht.1]);have y6:u∈Icc (-η) η:=⟨by linarith [hu.1],by linarith [hu.2]⟩;have y8:(0:J)∈Icc (-η) η:=⟨by linarith,by linarith⟩
  have p0:(1-t)*u∈Icc (-η) η:=by
   have xi:|(1-t)*u|<=η/2:=by
    rw[abs_mul,abs_of_nonneg wr];have wf:|u|<=η/2:=abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
    calc (1-t)*|u|<=1*(η/2):=mul_le_mul xl wf (abs_nonneg u) zero_le_one
      _=η/2:=oM _
   have:=abs_le.mp xi;exact⟨by linarith [this.1],by linarith [this.2]⟩
  have z4:b.w (e q.1 0)=Z:=(by dsimp only[e];rw[zs,az,j];exact q.2);refine⟨vn q.1 q.2 ((1-t)*u) p0,fun hr=>?_,fun hr=>?_⟩
  . have h1:0<=(1-t)*u:=mNn wr hr;have h2:(1-t)*u<=u:=mul_le_of_le_one_left hr xl;exact⟨by rw[<-z4];exact (h3 q.1 q.2).monotoneOn y8 p0 h1,(h3 q.1 q.2).monotoneOn p0 y6 h2⟩
  . have h1:(1-t)*u<=0:=mul_nonpos_of_nonneg_of_nonpos wr hr;have h2:u<=(1-t)*u:=(by nlinarith)
    exact⟨(h3 q.1 q.2).monotoneOn y6 p0 h2,
       by rw[<-z4];exact (h3 q.1 q.2).monotoneOn p0 y8 h1⟩
 have xk:Ne0 (Hq0 (i1∩T:Set M) dW):=by
  have V:∀p:(i1∩T:Set M),p.1∈y2:=fun p=>z3 ▸ p.2;let hk:Set (i1∩T:Set M):={p|p.1∈dW};have qs:dW⊆i1∩T:=fun q hq=>(by change b.w q=Z at hq;exact⟨by change b.w q < _;linarith,by change _ < b.w q;linarith⟩)
  have hb:∀z:uI×(i1∩T:Set M),
    e (l z.2.1).1 ((1-z.1.1)*P z.2.1)∈i1∩T:=fun z=>by
   have xh:e (l z.2.1).1 ((1-z.1.1)*P z.2.1)∈y2:=by
    obtain⟨qk,f2⟩:=X z.2.1 (V z.2);change e (l z.2.1).1 (P z.2.1)=z.2.1 at f2;obtain⟨_,xe,vb⟩:=f1 (l z.2.1) (P z.2.1) qk z.1.1 z.1.2;have xz:|b.w z.2.1-Z| < f0:=V z.2;change |b.w _-Z| < f0;rw[abs_lt] at xz ⊢
    by_cases hr:0<=P z.2.1
    . obtain⟨vj,xo⟩:=xe hr;rw[f2] at xo;constructor <;> linarith
    . obtain⟨vj,xo⟩:=vb (le_of_not_ge hr);rw[f2] at vj;constructor <;> linarith
   rwa[<-z3] at xh
  have qu:Continuous (fun z:uI×(i1∩T:Set M) =>
    e (l z.2.1).1 ((1-z.1.1)*P z.2.1)) :=
   o.comp_continuous ((b.b.continuous.comp (cc1 (h4.comp_continuous (cc1 cf2) fun z=>V z.2))).add (((cc0.sub (cc1 cf1)).mul (z1.comp_continuous (cc1 cf2) fun z=>V z.2)).smul (b.p.comp (cc1 (h4.comp_continuous (cc1 cf2) fun z=>V z.2))))) (fun z=>(f1 (l z.2.1) (P z.2.1) (X z.2.1 (V z.2)).1 z.1.1 z.1.2).1)
  let H:C(uI×(i1∩T:Set M),(i1∩T:Set M)) :=
   ⟨fun z=>⟨e (l z.2.1).1 ((1-z.1.1)*P z.2.1),hb z⟩,qu.subtype_mk _⟩
  have h0:∀p:(i1∩T:Set M),H (0,p)=p:=fun p=>se (by change e (l p.1).1 ((1-(0:J))*P p.1)=p.1;rw[sZ,oM];exact (X p.1 (V p)).2);have h1:∀p:(i1∩T:Set M),H (1,p)∈hk:=fun p=>(by change e (l p.1).1 ((1-(1:J))*P p.1)∈dW;dsimp only[e];rw[sS,zM,zs,az,j];exact (l p.1).2);have vc:∀q:hk,H (1,q.1)=q.1:=fun q=>se (by change e (l q.1.1).1 ((1-(1:J))*P q.1.1)=q.1.1;dsimp only[e];rw[sS,zM,zs,az,j,(y5 ⟨q.1.1,q.2⟩).1])
  let u1:hk≃ₜdW :=
   { toFun:=fun q=>⟨q.1.1,q.2⟩
     invFun:=fun q=>⟨⟨q.1,qs q.2⟩,q.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=(cc1 csv).subtype_mk _
     continuous_invFun:=(cs1 _).subtype_mk _ }
  exact⟨(v2 H h0 h1 vc).trans (v1 u1)⟩
 have ya:Ne0 (Hq0 T W):=by
  let vi:Set T:={p|p.1∈W}
  have vw:W⊆T:=fun p hp=>by change Z-f0 < b.w p;change Z<=b.w p at hp;linarith
  let Hval:uI×T->M:=fun z =>if Z<=b.w z.2.1 then z.2.1 else e (l z.2.1).1 ((1-z.1.1)*P z.2.1);have c0:∀p:T,b.w p.1<=Z->p.1∈y2:=fun p hp=>(by have ql:Z-f0 < b.w p.1:=p.2;change |b.w p.1-Z| < f0;rw[abs_lt];constructor <;> linarith)
  have ha:∀p:T,b.w p.1<=Z->P p.1<=0:=fun p hp=>by
   by_contra ql;push_neg at ql
   obtain⟨qk,f2⟩:=X p.1 (c0 p hp);change e (l p.1).1 (P p.1)=p.1 at f2;have y8:(0:J)∈Icc (-η) η:=⟨by linarith,by linarith⟩;have y6:P p.1∈Icc (-η) η:=⟨by linarith [qk.1],by linarith [qk.2]⟩;have xm:=h3 (l p.1).1 (l p.1).2 y8 y6 ql;have z4:b.w (e (l p.1).1 0)=Z:=(by dsimp only[e];rw[zs,az,j];exact (l p.1).2);change b.w (e (l p.1).1 0) < b.w (e (l p.1).1 (P p.1)) at xm;rw[z4,f2] at xm;linarith
  have qi:∀z:uI×T,Hval z∈T:=fun z=>by
   dsimp only[Hval]
   split_ifs with t0
   . exact z.2.2
   . have y9:b.w z.2.1<=Z:=le_of_not_ge t0;obtain⟨qk,f2⟩:=X z.2.1 (c0 z.2 y9);change e (l z.2.1).1 (P z.2.1)=z.2.1 at f2;obtain⟨_,_,vb⟩:=f1 (l z.2.1) (P z.2.1) qk z.1.1 z.1.2;have vj:=(vb (ha z.2 y9)).1;rw[f2] at vj;change Z-f0 < b.w _;exact lt_of_lt_of_le z.2.2 vj
  have z0:Continuous Hval:=by
   let x9:Set (uI×T):={z|Z<=b.w z.2.1};let h7:Set (uI×T):={z|b.w z.2.1<=Z};have hj:IsClosed x9:=isClosed_le cc0 (b.o.comp (cc1 cf2));have hh:IsClosed h7:=isClosed_le (b.o.comp (cc1 cf2)) cc0;have ve:x9∪h7=Set.univ:=(by ext z;simp only[mUn,x9,h7,mOp,smu,iff_true];exact le_total _ _);refine x1 hj hh ve ?_ ?_
   . exact (cc1 cf2).continuousOn.congr fun z hz=>by
      dsimp only[Hval];rw[if_pos (show Z<=b.w z.2.1 from hz)];rfl
   . have vf:ContinuousOn (fun z:uI×T=>e (l z.2.1).1 ((1-z.1.1)*P z.2.1)) h7 :=o.comp ((b.b.continuous.comp_continuousOn (csv.comp_continuousOn (h4.comp (cc1 cf2).continuousOn fun z hz=>c0 z.2 hz))).add (((cc0.sub (cc1 cf1)).continuousOn.mul (z1.comp (cc1 cf2).continuousOn fun z hz=>c0 z.2 hz)).smul (b.p.comp_continuousOn (csv.comp_continuousOn (h4.comp (cc1 cf2).continuousOn fun z hz=>c0 z.2 hz))))) (fun z hz=>(f1 (l z.2.1) (P z.2.1) (X z.2.1 (c0 z.2 hz)).1 z.1.1 z.1.2).1)
     exact vf.congr fun z hz=>by
      dsimp only[Hval]
      split_ifs with t0
      . have vk:b.w z.2.1=Z:=lA hz t0;have hd:=y5 ⟨z.2.1,vk⟩;dsimp only[e];rw[hd.2,mZ,zs,az,j,hd.1]
      . rfl
  let H:C(uI×T,T):=⟨fun z=>⟨Hval z,qi z⟩,z0.subtype_mk _⟩
  have h0:∀p:T,H (0,p)=p:=fun p=>se (by
   change Hval (0,p)=p.1;dsimp only[Hval]
   split_ifs with t0
   . rfl
   . change e (l p.1).1 ((1-(0:J))*P p.1)=p.1;rw[sZ,oM];exact (X p.1 (c0 p (le_of_not_ge t0))).2)
  have h1:∀p:T,H (1,p)∈vi:=fun p=>by
   change Hval (1,p)∈W;dsimp only[Hval]
   split_ifs with t0
   . exact t0
   . change Z<=b.w (e (l p.1).1 ((1-(1:J))*P p.1));dsimp only[e];rw[sS,zM,zs,az,j];exact le_of_eq (l p.1).2.symm
  have vc:∀w:vi,H (1,w.1)=w.1:=fun w=>se (by change Hval (1,w.1)=w.1.1;dsimp only[Hval];rw[if_pos (show Z<=b.w w.1.1 from w.2)])
  let u1:vi≃ₜW :=
   { toFun:=fun w=>⟨w.1.1,w.2⟩
     invFun:=fun w=>⟨⟨w.1,vw w.2⟩,w.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=(cc1 csv).subtype_mk _
     continuous_invFun:=(cs1 _).subtype_mk _ }
  exact⟨(v2 H h0 h1 vc).trans (v1 u1)⟩
 have hf:IsClosed W:=isClosed_le cc0 b.o;have z2:ICp W:=hf.isCompact;let k:O b.N≃L[J](Fin b.N->J):=eE (Fin b.N) J;let YW:Set (O b.N):=b.j '' W;let i0:Set (O b.N):=z7∩c⁻¹' T;have qg:iO T:=isOpen_lt cc0 b.o;have hg:iO i0:=o.isOpen_inter_preimage h6 qg;have qt:YW⊆i0:=(by rintro _ ⟨p,r2,rfl⟩;exact⟨vl ⟨p,rfl⟩,by change Z-f0 < b.w (c (b.j p));rw[j];change Z<=b.w p at r2;linarith⟩);let U:O b.N->O b.N:=fun x =>if Z<=b.w (c x) then wp x else b.j (l (c x)).1
 have qo:∀x∈i0,U x∈YW:=fun x hx=>by
  dsimp only[U]
  split_ifs with t0
  . exact⟨c x,t0,p1 x hx.1⟩
  . exact⟨(l (c x)).1,le_of_eq (l (c x)).2.symm,rfl⟩
 have vq:∀y∈YW,U y=y:=(by rintro _ ⟨p,r2,rfl⟩;dsimp only[U];rw[j p,if_pos (show Z<=b.w p from r2),wg _ ⟨p,rfl⟩])
 have qa:ContinuousOn U i0:=by
  rw[continuousOn_iff_continuous_restrict];let x9:Set i0:={x|Z<=b.w (c x.1)};let h7:Set i0:={x|b.w (c x.1)<=Z};have u0:Continuous (fun x:i0=>b.w (c x.1)) :=b.o.comp (o.comp_continuous csv fun x=>x.2.1);have hj:IsClosed x9:=isClosed_le cc0 u0;have hh:IsClosed h7:=isClosed_le u0 cc0;have ve:x9∪h7=Set.univ:=(by ext x;simp only[mUn,x9,h7,mOp,smu,iff_true];exact le_total _ _);refine x1 hj hh ve ?_ ?_
  . exact (wh.continuousOn.comp_continuous csv fun x=>x.2.1).continuousOn.congr fun x hx=>by
     change U x.1=wp x.1;dsimp only[U];rw[if_pos (show Z<=b.w (c x.1) from hx)]
  . have vs:∀x∈h7,c x.1∈y2:=fun x hx=>(by have ql:Z-f0 < b.w (c x.1):=x.2.2;have y9:b.w (c x.1)<=Z:=hx;change |b.w (c x.1)-Z| < f0;rw[abs_lt];constructor <;> linarith);have vf:ContinuousOn (fun x:i0=>b.j (l (c x.1)).1) h7 :=b.b.continuous.comp_continuousOn (csv.comp_continuousOn (h4.comp (o.comp_continuous csv fun x=>x.2.1).continuousOn vs))
    exact vf.congr fun x hx=>by
     change U x.1=_;dsimp only[U]
     split_ifs with t0
     . have vk:b.w (c x.1)=Z:=lA hx t0;rw[(y5 ⟨c x.1,vk⟩).1,p1 x.1 x.2.1]
     . rfl
 have hw:∃Q:J,0 < Q/\∀p∈W,∀τ∈Icc (0:J) Q,
    b.j p+τ•b.v p∈z7/\Z<=b.w (c (b.j p+τ•b.v p)):=by
  have y0:∀F∈W,∃ (Wp:Set M) (tp:J),iO Wp/\F∈Wp/\0 < tp/\∀p∈W∩Wp,∀τ∈Icc (0:J) tp,
     b.j p+τ•b.v p∈z7/\Z<=b.w (c (b.j p+τ•b.v p)):=by
   intro F wi;let G:M×J->O b.N:=fun z=>b.j z.1+z.2•b.v z.1;have w0:Continuous G :=(b.b.continuous.comp cf1).add (cf2.smul (b.p.comp cf1));have vm:G (F,0)=b.j F:=(by simp[G]);have y7:G⁻¹' z7∈𝓝 (F,(0:J)) :=w0.continuousAt.preimage_mem_nhds (by rw[vm];exact h6.mem_nhds (vl ⟨F,rfl⟩))
   by_cases wl:b.w F<=Z+f0/2
   . have xt:Z<=b.u F:=(by have h1:b.w F<=2*b.z:=(by linarith [b.k]);have:=b.l F h1;change Z<=b.w F at wi;linarith);have qb:CA (fun x=>fderiv J (b.w∘c) x) (b.j F) :=((i2.contDiffAt (h6.mem_nhds (vl ⟨F,rfl⟩))).fderiv_right (m:=1) (by norm_num)).continuousAt;have z9:CA (fun z:M×J=>fderiv J (b.w∘c) (G z) (b.v z.1)) (F,(0:J)) :=(ContinuousAt.comp (f:=G) (by rw[vm];exact qb) w0.continuousAt).clm_apply (b.p.continuousAt.comp continuousAt_fst);have we:Z/2 < fderiv J (b.w∘c) (G (F,0)) (b.v F):=(by rw[vm,y3 F];linarith);have h5:{z:M×J|Z/2 < fderiv J (b.w∘c) (G z) (b.v z.1)}∈𝓝 (F,(0:J)) :=z9.eventually (lt_mem_nhds we);rw[nhds_prod_eq,mem_prod_iff] at y7 h5;obtain⟨A1,ww,B1,wu,vh⟩:=y7;obtain⟨A2,wv,B2,wt,vg⟩:=h5;obtain⟨Wp,v0,r1,r0⟩:=mem_nhds_iff.mp (inter_mem ww wv);obtain⟨wo,va,p2⟩:=Metric.mem_nhds_iff.mp (inter_mem wu wt);refine⟨Wp,wo/2,r1,r0,half_pos va,fun p ⟨r2,z6⟩ τ y1=>?_⟩
     have y4:∀s∈Icc (0:J) τ,b.j p+s•b.v p∈z7/\
       0 < fderiv J (b.w∘c) (b.j p+s•b.v p) (b.v p):=fun s hs=>by
      have wa:s∈B1∩B2:=p2 (by rw[mmb,Real.dist_eq,sZ,abs_lt];constructor <;> linarith [hs.1,hs.2,y1.2]);have z5:p∈A1∩A2:=v0 z6;exact⟨vh (a:=(p,s)) ⟨z5.1,wa.1⟩,lt_trans (half_pos qm) (vg (a:=(p,s)) ⟨z5.2,wa.2⟩)⟩
     refine⟨(y4 τ ⟨y1.1,le_rfl⟩).1,?_⟩
     have wj:MonotoneOn (fun s=>b.w (c (b.j p+s•b.v p))) (Icc 0 τ):=by
      have vd:∀s∈Icc (0:J) τ,HD (fun t=>b.w (c (b.j p+t•b.v p)))
        (fderiv J (b.w∘c) (b.j p+s•b.v p) (b.v p)) s:=fun s hs=>by
       have hd:=(i2.contDiffAt (h6.mem_nhds (y4 s hs).1)).differentiableAt (by simp);have hl:HD (fun t:J=>b.j p+t•b.v p) (b.v p) s:=(by have:=((hasDerivAt_id s).smul_const (b.v p)).const_add (b.j p);rwa[os] at this);exact hd.hasFDerivAt.comp_hasDerivAt s hl
      exact monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) (fun s hs=>(vd s hs).continuousAt.continuousWithinAt) (fun s hs=>(vd s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs=>by rw[(vd s (interior_subset hs)).deriv];exact (y4 s (interior_subset hs)).2.le)
     have y9:=wj ⟨le_rfl,y1.1⟩ ⟨y1.1,le_rfl⟩ y1.1;dsimp only at y9;rw[zs,az,j] at y9;exact le_trans r2 y9
   . have ql:Z < b.w F:=(by linarith [not_le.mp wl])
     have z8:CA (fun z:M×J=>b.w (c (G z))) (F,(0:J)) :=ContinuousAt.comp (g:=b.w∘c) (f:=G) (by rw[vm];exact (b.o.comp_continuousOn o).continuousAt (h6.mem_nhds (vl ⟨F,rfl⟩)))
       w0.continuousAt
     have wd:Z < b.w (c (G (F,0))):=(by rw[vm,j];exact ql);have h5:{z:M×J|Z < b.w (c (G z))}∈𝓝 (F,(0:J)) :=z8.eventually (lt_mem_nhds wd);rw[nhds_prod_eq,mem_prod_iff] at y7 h5;obtain⟨A1,ww,B1,wu,vh⟩:=y7;obtain⟨A2,wv,B2,wt,vg⟩:=h5;obtain⟨Wp,v0,r1,r0⟩:=mem_nhds_iff.mp (inter_mem ww wv);obtain⟨wo,va,p2⟩:=Metric.mem_nhds_iff.mp (inter_mem wu wt);refine⟨Wp,wo/2,r1,r0,half_pos va,fun p ⟨_,z6⟩ τ y1=>?_⟩;have qv:τ∈B1∩B2:=p2 (by rw[mmb,Real.dist_eq,sZ,abs_lt];constructor <;> linarith [y1.1,y1.2]);have z5:p∈A1∩A2:=v0 z6;exact⟨vh (a:=(p,τ)) ⟨z5.1,qv.1⟩,le_of_lt (vg (a:=(p,τ)) ⟨z5.2,qv.2⟩)⟩
  obtain⟨wz,qy⟩:=hv;have xu:W.Nonempty:=⟨wz,le_of_eq qy.symm⟩;obtain⟨vz,qw⟩:=z2.elim_finite_subcover (fun p:W=>cc (y0 p.1 p.2)) (fun p=>(ccs (ccs (y0 p.1 p.2))).1) (fun p hp=>miU.mpr ⟨⟨p,hp⟩,(ccs (ccs (y0 p hp))).2.1⟩);have qx:vz.Nonempty:=(by rcases miU2.mp (qw (le_of_eq qy.symm)) with ⟨p,xw,_⟩;exact⟨p,xw⟩);let Q:J:=vz.inf' qx (fun p=>cc (ccs (y0 p.1 p.2)));have v:0 < Q:=(lt_inf'_iff qx).mpr fun p _ =>(ccs (ccs (y0 p.1 p.2))).2.2.1;refine⟨Q,v,fun p r2 τ y1=>?_⟩;rcases miU2.mp (qw r2) with ⟨p',xf,z6⟩;have y9:=inf'_le (f:=fun r:W=>cc (ccs (y0 r.1 r.2))) xf;exact (ccs (ccs (y0 p'.1 p'.2))).2.2.2 p ⟨r2,z6⟩ τ ⟨y1.1,y1.2.trans y9⟩
 obtain⟨Q,v,Y⟩:=hw;let Y':Set (Fin b.N->J):=k '' YW;let U':Set (Fin b.N->J):=k '' i0;have qd:ICp YW:=z2.image b.b.continuous;have qe:ICp Y':=qd.image k.continuous;have qh:iO U':=k.toHomeomorph.isOpenMap _ hg;have wb:Y'⊆U':=image_mono qt
 let d:W≃ₜY' :=
  { toFun:=fun p=>⟨k (b.j p.1),⟨b.j p.1,⟨p.1,p.2,rfl⟩,rfl⟩⟩
    invFun:=fun y'=>⟨c (k.symm y'.1),by
     rcases y'.2 with ⟨_,⟨p,r2,rfl⟩,ho⟩;rw[<-ho,k.symm_apply_apply,j];exact r2⟩
    left_inv:=fun p=>se (by change c (k.symm (k (b.j p.1)))=p.1;rw[k.symm_apply_apply,j])
    right_inv:=fun y'=>se (by rcases y'.2 with ⟨_,⟨p,r2,rfl⟩,ho⟩;change k (b.j (c (k.symm y'.1)))=y'.1;rw[<-ho,k.symm_apply_apply,j])
    continuous_toFun:=((k.continuous.comp b.b.continuous).comp csv).subtype_mk _
    continuous_invFun:=(o.comp_continuous (k.symm.continuous.comp csv) (fun y'=>by rcases y'.2 with ⟨_,⟨p,_,rfl⟩,ho⟩;change k.symm y'.1∈z7;rw[<-ho,k.symm_apply_apply];exact vl ⟨p,rfl⟩)).subtype_mk (fun y'=>by rcases y'.2 with ⟨_,⟨p,r2,rfl⟩,ho⟩;change c (k.symm y'.1)∈W;rw[<-ho,k.symm_apply_apply,j];exact r2) }
 let r':C(U',Y') :=
  ⟨fun x'=>⟨k (U (k.symm x'.1)),⟨U (k.symm x'.1),qo _ (by rcases x'.2 with ⟨x,hx,wq⟩;rw[<-wq,k.symm_apply_apply];exact hx),rfl⟩⟩,(k.continuous.comp (qa.comp_continuous (k.symm.continuous.comp csv) (fun x'=>by rcases x'.2 with ⟨x,hx,wq⟩;change k.symm x'.1∈i0;rw[<-wq,k.symm_apply_apply];exact hx))).subtype_mk _⟩
 have qp:∀y':Y',r' ⟨y'.1,wb y'.2⟩=y':=fun y'=>(by rcases y' with ⟨_,⟨y,hy,rfl⟩⟩;apply se;change k (U (k.symm (k y)))=k y;rw[k.symm_apply_apply,vq y hy])
 let fW:C(W,W) :=
  ⟨fun p=>⟨c (b.j p.1+Q•b.v p.1),(Y p.1 p.2 Q ⟨v.le,le_rfl⟩).2⟩,(o.comp_continuous ((b.b.continuous.comp csv).add ((b.p.comp csv).const_smul Q)) (fun p=>(Y p.1 p.2 Q ⟨v.le,le_rfl⟩).1)).subtype_mk _⟩
 have qq:∀p:W,fW p≠p:=fun p vk=>by
  have xd:c (b.j p.1+Q•b.v p.1)=p.1:=ca val vk;have xn:b.j p.1+Q•b.v p.1∈z7:=(Y p.1 p.2 Q ⟨v.le,le_rfl⟩).1;have vr:wp (b.j p.1+Q•b.v p.1)=b.j p.1:=(by rw[<-p1 _ xn,xd])
  have xg:∀z∈sRg b.j,‖(b.j p.1+Q•b.v p.1)-b.j p.1‖ ≤
    ‖(b.j p.1+Q•b.v p.1)-z‖:=fun z hz=>by
   have:=vp _ xn z hz;rwa[vr] at this
  let φ:=chM n p.1;have ws:=mcs (O n) p.1;have hxc:=φ.map_source ws;obtain⟨r,vo,xq⟩:=mOi.mp φ.open_target (φ p.1) hxc;let γ:O n->O b.N:=fun u=>b.j (φ.symm (φ p.1+u));have xc:γ 0=b.j p.1:=(by dsimp only[γ];rw[az,φ.left_inv ws]);have qn:DA J γ 0:=(by have wx:φ p.1+(0:O n)=φ p.1:=az _;exact DifferentiableAt.comp (g:=b.j∘φ.symm) (f:=fun u:O n=>φ p.1+u) (0:O n) (by rw[wx];exact ((b.a p.1).1.contDiffAt (φ.open_target.mem_nhds hxc)).differentiableAt (by simp)) ((differentiableAt_const (φ p.1)).add differentiableAt_id));have xb:fderiv J γ 0 (b.g p.1 p.1)=b.v p.1:=(by have xa:=((b.a p.1).1.contDiffAt (φ.open_target.mem_nhds hxc)).differentiableAt (by simp);have xv:HasFDerivAt (fun u:O n=>φ p.1+u) (ContinuousLinearMap.id J (O n)) 0 :=(hasFDerivAt_id (0:O n)).const_add (φ p.1);have xy:HasFDerivAt γ (fderiv J (b.j∘φ.symm) (φ p.1)) 0:=(by have wx:φ p.1+(0:O n)=φ p.1:=az _;have hc:=(by rw[wx];exact xa.hasFDerivAt:HasFDerivAt (b.j∘φ.symm) _ (φ p.1+0)).comp 0 xv;rwa[ContinuousLinearMap.comp_id] at hc);rw[xy.fderiv];exact ((b.a p.1).2.2.2 p.1 ws).2.1.symm);have qz:=v4 xg vo xc (fun u _=>⟨_,rfl⟩) qn (b.g p.1 p.1);rw[aSc,xb,real_inner_smul_left,real_inner_self_eq_norm_sq] at qz;have vu:‖b.v p.1‖^2=0:=(mul_eq_zero.mp qz).resolve_left v.ne';have xj:b.v p.1=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp vu);have xx:chM n p.1 p.1∈b.S:=(b.t p.1).mp xj;have z4:b.w p.1=0:=(b.s p.1).mpr xx;have t0:Z<=b.w p.1:=p.2;linarith
 let f':C(Y',Y') :=
  (⟨d,d.continuous⟩:C(W,Y')).comp (fW.comp ⟨d.symm,d.symm.continuous⟩)
 have qr:∀y':Y',f' y'≠y':=fun y' h =>qq (d.symm y') (d.injective (by simpa[f'] using h))
 have qc:Ne0 (Ht0 f' (cI Y')):=by
  let H:C(uI×W,W) :=
   ⟨fun z=>⟨c (b.j z.2.1+((1-z.1.1)*Q)•b.v z.2.1),(Y z.2.1 z.2.2 ((1-z.1.1)*Q) ⟨mNn (by linarith [z.1.2.2]) v.le,mul_le_of_le_one_left v.le (by linarith [z.1.2.1])⟩).2⟩,(o.comp_continuous ((b.b.continuous.comp (cc1 cf2)).add (((cc0.sub (cc1 cf1)).mul cc0).smul (b.p.comp (cc1 cf2)))) (fun z=>(Y z.2.1 z.2.2 ((1-z.1.1)*Q) ⟨mNn (by linarith [z.1.2.2]) v.le,mul_le_of_le_one_left v.le (by linarith [z.1.2.1])⟩).1)).subtype_mk _⟩
  refine ⟨{
   toFun:=fun z=>d (H (z.1,d.symm z.2))
   continuous_toFun:=d.continuous.comp (H.continuous.comp (cf1.prodMk (d.symm.continuous.comp cf2)))
   map_zero_left:=fun y'=>by
    have h0:H (0,d.symm y')=fW (d.symm y'):=se (by change c (b.j _+((1-(0:J))*Q)•b.v _)=c (b.j _+Q•b.v _);rw[sZ,oM]);change d (H (0,d.symm y'))=d (fW (d.symm y'));rw[h0]
   map_one_left:=fun y'=>by
    have h1:H (1,d.symm y')=d.symm y':=se (by change c (b.j _+((1-(1:J))*Q)•b.v _)=_;rw[sS,zM,zs,az,j]);rw[h1];exact d.apply_symm_apply y' }⟩
 obtain⟨wn,wm,vx⟩:=s7 qe qh wb r' qp f' qr qc;obtain⟨vv,qj,qf⟩:=u9 (v1 d);refine⟨ya,xk,fun i=>(qj i).mpr (wn i),fun i hi=>(qf i).mpr (wm i hi),?_⟩;have hQ:(∑i∈frg (b.N+1),(-1:Q0)^i*(finrank Q0 ((SC W).H i):Q0))=0:=(by simp_rw[vv];exact vx);have wk:((∑i∈frg (b.N+1),(-1:ℤ)^i*(finrank Q0 ((SC W).H i):ℤ):ℤ):Q0)=0:=(by push_cast;exact hQ);exact_mod_cast wk
end WAndCollar
section DoubleAndMain
variable {n:ℕ} {M:Type} [TS M] [T2Space M]
 [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (O n) M]
def eP (N:ℕ):(O N×J)≃L[J]O (N+1):=by
 let b:O N≃L[J](Fin N->J):=eE (Fin N) J;let a:O (N+1)≃L[J](Fin (N+1)->J):=eE (Fin (N+1)) J
 let L:(O N×J) ≃ₗ[J] O (N+1) :=
  { toFun:=fun p=>a.symm (Fin.snoc (b p.1) p.2)
    invFun:=fun z=>(b.symm (Fin.init (a z)),a z (Fin.last N))
    left_inv:=fun p=>Prod.ext (by simp[Fin.init_snoc]) (by simp[Fin.snoc_last])
    right_inv:=fun z=>by
     change a.symm (Fin.snoc (b (b.symm (Fin.init (a z)))) (a z (Fin.last N)))=z;rw[b.apply_symm_apply,Fin.snoc_init_self,a.symm_apply_apply]
    map_add':=fun p q=>by
     apply a.injective;rw[ma,a.apply_symm_apply,a.apply_symm_apply,a.apply_symm_apply];ext i;refine Fin.lastCases ?_ ?_ i
     . simp[Fin.snoc_last]
     . intro j;simp[Fin.snoc_castSucc]
    map_smul':=fun c p=>by
     apply a.injective;simp only[RingHom.id_apply,ms,a.apply_symm_apply];ext i;refine Fin.lastCases ?_ ?_ i
     . simp[Fin.snoc_last]
     . intro j;simp[Fin.snoc_castSucc] }
 exact L.toContinuousLinearEquiv
lemma ePs {N:ℕ}(x:O N×J):(eP (N:=N)).symm (eP (N:=N) x)=x:=(eP (N:=N)).symm_apply_apply x
lemma x4 (b:GC n M){f:J}{a:M}{c:J}(y:c^2=b.w a-f)(l:c≠0) :
  let eP:=eP b.N;let DW:Set (O (b.N+1)):={z|∃ (p:M) (s:J),s^2=b.w p-f/\z=eP (b.j p,s)};let o:O (b.N+1):=eP (b.j a,c)
  ∃ (k:J) (X:O n->O (b.N+1)) (W₀:Set (O (b.N+1))) (w:O n),0 < k/\iO W₀/\o∈W₀/\X 0=o/\CDO J 2 X (ball (0:O n) k)/\Function.Injective (fderiv J X 0)/\fderiv J X 0 w=eP ((2*c)•b.v a,b.u a)/\(∀u∈ball (0:O n) k,X u∈DW)/\
   (∀U:J,0 < U->U<=k->∃δ > 0,DW∩ball o δ⊆X '' ball (0:O n) U):=by
 intro eP DW o;let d:=chM n a;let i:=d a;have V:=mcs (O n) a;have hxc:=d.map_source V;have r:0 < b.w a-f:=(by rw[<-y];exact sq_pos_of_ne_zero l);let t:J:=if 0 < c then 1 else -1;have f0:t^2=1:=(by dsimp only[t];split_ifs <;> norm_num)
 have F:t*sqrt (b.w a-f)=c:=by
  rw[<-y,Real.sqrt_sq_eq_abs];dsimp only[t]
  split_ifs with h
  . rw[oM,abs_of_pos h]
  . have z3:c < 0:=lt_of_le_of_ne (not_lt.mp h) l;rw[abs_of_neg z3];ring
 have G:CA (fun x=>b.w (d.symm x)-f) i :=((b.a a).2.1.contDiffAt (d.open_target.mem_nhds hxc)).continuousAt.sub cA0;have Y:b.w (d.symm i)-f=b.w a-f:=(by dsimp only[i];rw[d.left_inv V]);have h0:{x:O n|0 < b.w (d.symm x)-f}∈𝓝 i :=G.eventually (lt_mem_nhds (by change 0 < b.w (d.symm i)-f;rw[Y];exact r));obtain⟨k,y1,j⟩:=Metric.mem_nhds_iff.mp (inter_mem (d.open_target.mem_nhds hxc) h0);let X:O n->O (b.N+1):=fun u =>eP (b.j (d.symm (i+u)),t*sqrt (b.w (d.symm (i+u))-f));have y6:X 0=o:=(by dsimp only[X,o];rw[az,show d.symm i=a from d.left_inv V,F]);have p2:CDO J 2 X (ball (0:O n) k):=(by intro u hu;have v0:i+u∈ball i k:=(by simpa[mmb,dEq] using hu);have c0:i+u∈d.target:=(j v0).1;have r1:0 < b.w (d.symm (i+u))-f:=(j v0).2;have p0:CDA J 2 (fun v:O n=>i+v) u:=contDiffAt_const.add contDiffAt_id;have h1:CDA J 2 (fun v:O n=>b.j (d.symm (i+v))) u :=ContDiffAt.comp (g:=b.j∘d.symm) u (((b.a a).1.contDiffAt (d.open_target.mem_nhds c0)).of_le (by norm_num)) p0;have y3:CDA J 2 (fun v:O n=>b.w (d.symm (i+v))-f) u :=(ContDiffAt.comp (g:=b.w∘d.symm) u (((b.a a).2.1.contDiffAt (d.open_target.mem_nhds c0)).of_le (by norm_num)) p0).sub contDiffAt_const;have h2:CDA J 2 (fun v:O n=>t*sqrt (b.w (d.symm (i+v))-f)) u :=contDiffAt_const.mul (y3.sqrt r1.ne');exact (eP.contDiff.contDiffAt.comp u (h1.prodMk h2)).contDiffWithinAt);let w0:O n→L[J]O b.N:=fderiv J (b.j∘d.symm) i;let W:O n→L[J]J:=fderiv J (b.w∘d.symm) i
 let z1:O n→L[J]O (b.N+1) :=
  eP.toContinuousLinearMap.comp (w0.prod ((t*(2*sqrt (b.w a-f))⁻¹)•W))
 have Z:HasFDerivAt X z1 0:=by
  have p0:HasFDerivAt (fun v:O n=>i+v) (ContinuousLinearMap.id J (O n)) 0 :=(hasFDerivAt_id (0:O n)).const_add i;have y9:i+(0:O n)=i:=az _;have y5:HasFDerivAt (fun v:O n=>b.j (d.symm (i+v))) w0 0:=(by have hd:=((b.a a).1.contDiffAt (d.open_target.mem_nhds hxc)).differentiableAt (by simp);have hc:=(by rw[y9];exact hd.hasFDerivAt:HasFDerivAt (b.j∘d.symm) w0 (i+0)).comp 0 p0;rwa[ContinuousLinearMap.comp_id] at hc);have y4:HasFDerivAt (fun v:O n=>b.w (d.symm (i+v))-f) W 0:=(by have hd:=((b.a a).2.1.contDiffAt (d.open_target.mem_nhds hxc)).differentiableAt (by simp);have hc:=(by rw[y9];exact hd.hasFDerivAt:HasFDerivAt (b.w∘d.symm) W (i+0)).comp 0 p0;rw[ContinuousLinearMap.comp_id] at hc;exact hc.sub_const f);have y8:HD sqrt (2*sqrt (b.w a-f))⁻¹ (b.w (d.symm (i+0))-f):=(by rw[az,Y,<-one_div];exact Real.hasDerivAt_sqrt r.ne')
  have z4:HasFDerivAt (fun v:O n=>t*sqrt (b.w (d.symm (i+v))-f))
    ((t*(2*sqrt (b.w a-f))⁻¹)•W) 0:=by
   have hc:=(y8.comp_hasFDerivAt 0 y4).const_mul t;have y2:t•((2*sqrt (b.w a-f))⁻¹•W)=(t*(2*sqrt (b.w a-f))⁻¹)•W :=smul_smul _ _ _;rwa[y2] at hc
  exact eP.hasFDerivAt.comp 0 (y5.prodMk z4)
 have h7:Function.Injective (fderiv J X 0):=(by rw[Z.fderiv];intro z6 z5 y2;have h1:=ca (fun z=>(eP.symm z).1) y2;simp only[z1,clca,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,prod_apply] at h1;exact ((b.a a).2.2.2 a V).1 h1)
 have h6:fderiv J X 0 ((2*c)•b.g a a)=eP ((2*c)•b.v a,b.u a):=by
  rw[Z.fderiv];change eP (w0 ((2*c)•b.g a a),(t*(2*sqrt (b.w a-f))⁻¹)*W ((2*c)•b.g a a))=_;congr 1;apply Prod.ext
  . dsimp;rw[ms,((b.a a).2.2.2 a V).2.1.symm]
  . dsimp;rw[ms,smul_eq_mul,((b.a a).2.2.2 a V).2.2.1.symm];have i0:0 < sqrt (b.w a-f):=Real.sqrt_pos.mpr r
    have h1:t*(2*sqrt (b.w a-f))⁻¹*(2*c)=1:=by
     rw[<-F];have r2:sqrt (b.w a-f)≠0:=i0.ne'
     calc t*(2*sqrt (b.w a-f))⁻¹*(2*(t*sqrt (b.w a-f)))
         = t^2*((2*sqrt (b.w a-f))⁻¹*(2*sqrt (b.w a-f))):=by ring
       _=1*1:=by rw[f0,inv_mul_cancel₀ (mul_ne_zero two_ne_zero r2)]
       _=1:=oM 1
    calc t*(2*sqrt (b.w a-f))⁻¹*(2*c*b.u a)
        = (t*(2*sqrt (b.w a-f))⁻¹*(2*c))*b.u a:=by ring
      _=1*b.u a:=by rw[h1]
      _=b.u a:=oM _
 refine⟨k,X,Set.univ,(2*c)•b.g a a,y1,isOpen_univ,trivial,y6,p2,h7,h6,fun u hu=>?_,fun U y0 _=>?_⟩
 . have v0:i+u∈ball i k:=(by simpa[mmb,dEq] using hu);refine⟨d.symm (i+u),t*sqrt (b.w (d.symm (i+u))-f),?_,rfl⟩;rw[mul_pow,f0,oM,Real.sq_sqrt (j v0).2.le]
 . let z0:Set M:=d.source∩d⁻¹' ball i U;have h3:iO z0:=d.continuousOn.isOpen_inter_preimage d.open_source mob;obtain⟨p1,h4,f1⟩:=b.b.isOpen_iff.mp h3;have f2:b.j a∈p1:=(by have:a∈b.j⁻¹' p1:=(by rw[f1];exact⟨V,mem_ball_self y0⟩);exact this);let e:Set J:=if 0 < c then Set.Ioi 0 else Set.Iio 0;have T:iO e:=(by dsimp only[e];split_ifs <;> [exact isOpen_Ioi;exact isOpen_Iio])
   have Q:c∈e:=by
    dsimp only[e];split_ifs with h
    . exact h
    . exact lt_of_le_of_ne (not_lt.mp h) l
   let i2:Set (O (b.N+1)):=eP.symm⁻¹' (p1×ˢe);have R:iO i2:=(h4.prod T).preimage eP.symm.continuous;have P:o∈i2:=(by change eP.symm (eP (b.j a,c))∈p1×ˢe;rw[ePs];exact⟨f2,Q⟩);obtain⟨δ,z2,h5⟩:=mOi.mp R o P;refine⟨δ,z2,fun z ⟨y7,r0⟩=>?_⟩;rcases y7 with ⟨p,s,x9,rfl⟩;have q:=h5 r0;change eP.symm (eP (b.j p,s))∈p1×ˢe at q;rw[ePs] at q;have i1:p∈z0:=(by rw[<-f1];exact q.1);refine⟨d p-i,by simpa[mmb,dEq] using i1.2,?_⟩;dsimp only[X];rw[add_sub_cancel,d.left_inv i1.1]
   have t0:t*sqrt (b.w p-f)=s:=by
    rw[<-x9,Real.sqrt_sq_eq_abs];dsimp only[t,e] at q ⊢
    split_ifs with h
    . rw[if_pos h] at q;have u0:0 < s:=q.2;rw[oM,abs_of_pos u0]
    . rw[if_neg h] at q;have u1:s < 0:=q.2;rw[abs_of_neg u1];ring
   rw[t0]
lemma x5 (b:GC n M){ε:J}{c:M}(f1:b.w c=ε)(T:0 < b.u c) :
  let eP:=eP b.N;let DW:Set (O (b.N+1)):={z|∃ (p:M) (s:J),s^2=b.w p-ε/\z=eP (b.j p,s)};let l:O (b.N+1):=eP (b.j c,0)
  ∃ (t:J) (Z:O n->O (b.N+1)) (W₀:Set (O (b.N+1))) (w:O n),0 < t/\iO W₀/\l∈W₀/\Z 0=l/\CDO J 2 Z (ball (0:O n) t)/\Function.Injective (fderiv J Z 0)/\fderiv J Z 0 w=eP ((2*(0:J))•b.v c,b.u c)/\(∀u∈ball (0:O n) t,Z u∈DW)/\
   (∀e:J,0 < e->e<=t->∃δ > 0,DW∩ball l δ⊆Z '' ball (0:O n) e):=by
 intro eP DW l;let o:=chM n c;let f:=o c;have y4:=mcs (O n) c;have hxc:=o.map_source y4;obtain⟨d,p2,p1,r2,F,i,_,h5,_,h0,U,k⟩ :=w6 b f1 T;let L:O n→L[J]J:=fderiv J (b.w∘o.symm) f;let a:O n:=(b.u c)⁻¹•b.g c c;let Pker:O n→L[J]O n:=ContinuousLinearMap.id J (O n)-L.smulRight a;have z1:∀w:O n,L (Pker w)=0:=fun w=>(by change L (w-L w•a)=0;rw[mB,ms,smul_eq_mul,i,mO,sS]);have X:Pker a=0:=(by change a-L a•a=0;rw[i,os,sS]);have qa:∀w:O n,Pker (Pker w)=Pker w:=fun w=>(by change Pker w-L (Pker w)•a=Pker w;rw[z1 w,zs,sZ]);let Q:O n->O n:=fun u=>f+Pker u+(L u)^2•a;have y5:Q 0=f:=(by simp[Q]);have u0:ContDiff J 2 Q :=(contDiff_const.add Pker.contDiff).add ((L.contDiff.pow 2).smul contDiff_const);have z0:HasFDerivAt Q Pker 0:=(by have h1:HasFDerivAt (fun u:O n=>f+Pker u) Pker 0 :=Pker.hasFDerivAt.const_add f;have h2:HasFDerivAt (fun u:O n=>(L u)^2•a) (0:O n→L[J]O n) 0:=(by have ho:HasFDerivAt (fun u:O n=>(L u)^2) (0:O n→L[J]J) 0:=(by have h:=(L.hasFDerivAt (x:=(0:O n))).pow 2;have y6:((2:ℕ)•L (0:O n)^(2-1))•L=(0:O n→L[J]J):=(by simp only[mz,Nat.reduceSub,pow_one,smul_zero,zs]);rwa[y6] at h);have hq:=ho.smul_const a;simpa using hq);have z8:=h1.add h2;rwa[az] at z8);obtain⟨hk,f0,r1⟩:=h5.contDiffOn (m:=3) le_rfl (by simp);obtain⟨z9,z6,j⟩:=Metric.mem_nhds_iff.mp (inter_mem (d.open_target.mem_nhds p1) f0);have y3:Q⁻¹' ball f z9∈𝓝 (0:O n) :=u0.continuous.continuousAt.preimage_mem_nhds (by rw[y5];exact ball_mem_nhds f z6);obtain⟨t,y8,q⟩:=Metric.mem_nhds_iff.mp y3;let Z:O n->O (b.N+1):=fun u=>eP (b.j (o.symm (d.symm (Q u))),L u);have z3:Z 0=l:=(by dsimp only[Z,l];rw[y5,F,show o.symm f=c from o.left_inv y4,mz]);have x9:CDO J 2 Z (ball (0:O n) t):=(by intro u hu;have G:Q u∈ball f z9:=q hu;have y2:Q u∈d.target∩hk:=j G;have y9:d.symm (Q u)∈o.target:=(k (Q u) y2.1).1;have h6:CDA J 2 d.symm (Q u) :=((r1.mono (j.trans Set.inter_subset_right)).of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds G);have h1:CDA J 2 (fun v:O n=>d.symm (Q v)) u :=ContDiffAt.comp (g:=d.symm) u h6 u0.contDiffAt;have h2:CDA J 2 (fun v:O n=>b.j (o.symm (d.symm (Q v)))) u :=ContDiffAt.comp (g:=b.j∘o.symm) u (((b.a c).1.contDiffAt (o.open_target.mem_nhds y9)).of_le (by norm_num)) h1;exact (eP.contDiff.contDiffAt.comp u (h2.prodMk L.contDiff.contDiffAt)).contDiffWithinAt);let w0:O n→L[J]O b.N:=fderiv J (b.j∘o.symm) f;let hh:O n→L[J]O (b.N+1):=eP.toContinuousLinearMap.comp ((w0.comp Pker).prod L);have V:HasFDerivAt Z hh 0:=(by have h1:HasFDerivAt (fun v:O n=>d.symm (Q v)) Pker 0:=(by have hc:=(by rw[y5];exact h0:HasFDerivAt d.symm _ (Q 0)).comp 0 z0;rwa[ContinuousLinearMap.id_comp] at hc);have z2:=((b.a c).1.contDiffAt (o.open_target.mem_nhds hxc)).differentiableAt (by simp);have h2:HasFDerivAt (fun v:O n=>b.j (o.symm (d.symm (Q v)))) (w0.comp Pker) 0:=(by have qf:d.symm (Q 0)=f:=(by rw[y5,F]);exact (by rw[qf];exact z2.hasFDerivAt:HasFDerivAt (b.j∘o.symm) w0 (d.symm (Q 0))).comp 0 h1);exact eP.hasFDerivAt.comp 0 (h2.prodMk L.hasFDerivAt));have p0:Function.Injective (fderiv J Z 0):=(by rw[V.fderiv,injective_iff_map_eq_zero];intro w hw;have h1:=ca (fun z=>(eP.symm z).1) hw;have h2:=ca (fun z=>(eP.symm z).2) hw;simp only[hh,mz,clca,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,prod_apply] at h1 h2;have qe:w0 (Pker w)=0:=h1;have qd:L w=0:=h2;have qb:Pker w=0:=(by have z7:=((b.a c).2.2.2 c y4).1;exact z7 (by rw[qe,mz]));have c0:w=Pker w+L w•a:=(by change w=(w-L w•a)+L w•a;abel);rw[c0,qb,qd,zs,az])
 have i2:fderiv J Z 0 (b.u c•a)=eP ((2*(0:J))•b.v c,b.u c):=by
  rw[V.fderiv];change eP (w0 (Pker (b.u c•a)),L (b.u c•a))=eP ((2*(0:J))•b.v c,b.u c);congr 1;apply Prod.ext
  . dsimp;rw[ms,X,smul_zero,mz,mZ,zs]
  . dsimp;rw[ms,smul_eq_mul,i,mO]
 refine⟨t,Z,Set.univ,b.u c•a,y8,isOpen_univ,trivial,z3,x9,p0,i2,fun u hu=>?_,fun e hj _=>?_⟩
 . have t0:Q u∈d.target:=(j (q hu)).1;refine⟨o.symm (d.symm (Q u)),L u,?_,rfl⟩;rw[(k (Q u) t0).2];have z5:Q u-f=Pker u+(L u)^2•a:=(by dsimp only[Q];abel);rw[z5,ma,z1 u,zA,ms,smul_eq_mul,i,mO]
 . let rP:J:=e/(2*(‖Pker‖+1));let rS:J:=e/(2*(‖a‖+1));have hv:0 < rP:=(by positivity);have hr:0 < rS:=(by positivity);let hg:Set M:=o.source∩o⁻¹' (d.source∩d⁻¹' ball f rP);have h7:iO hg :=o.continuousOn.isOpen_inter_preimage o.open_source (d.continuousOn.isOpen_inter_preimage d.open_source mob);obtain⟨v0,i0,W⟩:=b.b.isOpen_iff.mp h7;have f2:b.j c∈v0:=(by have:c∈b.j⁻¹' v0:=(by rw[W];exact⟨y4,p2,by rw[Set.mem_preimage,r2];exact mem_ball_self hv⟩);exact this);let u1:Set (O (b.N+1)):=eP.symm⁻¹' (v0×ˢball (0:J) rS);have R:iO u1:=(i0.prod mob).preimage eP.symm.continuous;have P:l∈u1:=(by change eP.symm (eP (b.j c,0))∈v0×ˢball (0:J) rS;rw[ePs];exact⟨f2,mem_ball_self hr⟩);obtain⟨δ,hl,i1⟩:=mOi.mp R l P;refine⟨δ,hl,fun z ⟨z4,y0⟩=>?_⟩;rcases z4 with ⟨p,s,y7,rfl⟩;have Y:=i1 y0;change eP.symm (eP (b.j p,s))∈v0×ˢball (0:J) rS at Y;rw[ePs] at Y;have r:p∈hg:=(by rw[<-W];exact Y.1);let y:O n:=d (o p);let u:O n:=Pker (y-f)+s•a
   have r0:u∈ball (0:O n) e:=by
    rw[mmb,dist_zero_right];have h1:‖y-f‖ < rP:=(by simpa[mmb,dEq] using r.2.2);have h2:|s| < rS:=(by simpa[mmb,Real.dist_eq] using Y.2);have h3:‖Pker (y-f)‖ < e/2:=(by have ha:‖Pker (y-f)‖<=‖Pker‖*‖y-f‖:=lOn _ _;have hb:‖Pker‖*‖y-f‖<=(‖Pker‖+1)*‖y-f‖ :=mlr (by linarith) (nn _);have hc:(‖Pker‖+1)*‖y-f‖ < (‖Pker‖+1)*rP :=mul_lt_mul_of_pos_left h1 (by positivity);have hd:(‖Pker‖+1)*rP=e/2:=(by dsimp only[rP];field_simp[(by positivity : (‖Pker‖+1)≠0)]);linarith);have h4:‖s•a‖ < e/2:=(by rw[nSm,Real.norm_eq_abs];have ha:|s| * ‖a‖<=|s| * (‖a‖+1):=mll (by linarith) (abs_nonneg s);have hb:|s| * (‖a‖+1) < rS*(‖a‖+1):=mul_lt_mul_of_pos_right h2 (by positivity);have hc:rS*(‖a‖+1)=e/2:=(by dsimp only[rS];field_simp[(by positivity : (‖a‖+1)≠0)]);linarith)
    calc ‖u‖<=‖Pker (y-f)‖+‖s•a‖:=nAl _ _
      _ < e/2+e/2:=add_lt_add h3 h4
      _=e:=by ring
   refine⟨u,r0,?_⟩;have hf:L u=s:=(by dsimp only[u];rw[ma,z1,zA,ms,smul_eq_mul,i,mO]);have hy:Pker u=Pker (y-f):=(by dsimp only[u];rw[ma,qa,ms,X,smul_zero,az]);have qc:L (y-f)=s^2:=(by have h:=(U (o p) r.2.1).2;rw[o.left_inv r.1] at h;rw[h,<-y7]);have hx:Q u=y:=(by dsimp only[Q];rw[hy,hf,<-qc];have y1:y-f=Pker (y-f)+L (y-f)•a:=(by change y-f=((y-f)-L (y-f)•a)+L (y-f)•a;abel);have:=ca (f+·) y1.symm;rw[add_sub_cancel,<-add_assoc] at this;exact this);change eP (b.j (o.symm (d.symm (Q u))),L u)=eP (b.j p,s);rw[hx,hf,d.left_inv r.2.1,o.left_inv r.1]
lemma x6 (a:GC n M)(R:RM a){ε:J}(u1:0 < ε)(y2:2*ε<=a.z) :
  let eP:=eP a.N;let DW:Set (O (a.N+1)):={z|∃ (p:M) (s:J),s^2=a.w p-ε/\z=eP (a.j p,s)}
  (∀i,MF Q0 ((SC DW).H i))/\
  (∀i,a.N+1 < i->SS ((SC DW).H i))/\
  ∑i∈frg (a.N+2),(-1:ℤ)^i*(finrank Q0 ((SC DW).H i):ℤ)=0:=by
 rcases R with ⟨y7,_,g,_,y5,_,_,_,_,t,k,_,_,_,_⟩;intro eP DW
 have l:ICp DW:=by
  have y3:Ne0 M:=⟨Classical.choice (inferInstance:Ne0 M)⟩;obtain⟨y,_,h5⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty a.o.continuousOn;let R:J:=sqrt (a.w y+1);let K:Set (O (a.N+1)):=eP '' ((a.j '' Set.univ)×ˢIcc (-R) R);have h2:ICp K :=((isCompact_univ.image a.b.continuous).prod isCompact_Icc).image eP.continuous;have f:DW⊆K:=(by rintro z ⟨p,s,d,rfl⟩;refine⟨(a.j p,s),⟨⟨p,trivial,rfl⟩,?_⟩,rfl⟩;have i2:a.w p<=a.w y:=h5 trivial;have T:s^2<=R^2:=(by rw[Real.sq_sqrt (by linarith [a.q y])];linarith);have i1:|s|<=R:=(by have h1:=Real.sqrt_le_sqrt T;rw[Real.sqrt_sq_eq_abs,Real.sqrt_sq (Real.sqrt_nonneg _)] at h1;exact h1);exact abs_le.mp i1)
  have v:IsClosed DW:=by
   let C:Set (M×J):={q|q.2∈Icc (-R) R/\q.2^2=a.w q.1-ε};have L:IsClosed C :=(isClosed_Icc.preimage cf2).inter (isClosed_eq (cf2.pow 2) ((a.o.comp cf1).sub cc0));have h3:ICp C :=(isCompact_univ.prod isCompact_Icc).of_isClosed_subset L fun q hq=>⟨trivial,hq.1⟩
   have r0:DW=(fun q:M×J=>eP (a.j q.1,q.2)) '' C:=by
    ext z;constructor
    . rintro⟨p,s,d,rfl⟩;have i2:a.w p<=a.w y:=h5 trivial;have T:s^2<=R^2:=(by rw[Real.sq_sqrt (by linarith [a.q y])];linarith);have i1:|s|<=R:=(by have h1:=Real.sqrt_le_sqrt T;rw[Real.sqrt_sq_eq_abs,Real.sqrt_sq (Real.sqrt_nonneg _)] at h1;exact h1);exact⟨(p,s),⟨abs_le.mp i1,d⟩,rfl⟩
    . rintro⟨⟨p,s⟩,⟨_,d⟩,rfl⟩;exact⟨p,s,d,rfl⟩
   rw[r0];exact (h3.image (eP.continuous.comp ((a.b.continuous.comp cf1).prodMk cf2))).isClosed
  exact h2.of_isClosed_subset v f
 have b:∀c∈DW,∃ (e:J) (U:O n->O (a.N+1)) (V:Set (O (a.N+1))) (w:O n),0 < e/\iO V/\c∈V/\U 0=c/\CDO J 2 U (ball (0:O n) e)/\Function.Injective (fderiv J U 0)/\fderiv J U 0 w=eP ((2*(eP.symm c).2)•a.v (g (eP.symm c).1),a.u (g (eP.symm c).1))/\(∀u∈ball (0:O n) e,U u∈DW)/\
    (∀h7:J,0 < h7->h7<=e->∃δ > 0,DW∩ball c δ⊆U '' ball (0:O n) h7):=by
  rintro c ⟨j,h6,W,rfl⟩;have x9:eP.symm (eP (a.j j,h6))=(a.j j,h6):=ePs _;rw[x9,k j]
  by_cases h4:h6=0
  . subst h4;have Z:a.w j=ε:=(by linarith);have F:0 < a.u j:=(by have h1:a.w j<=2*a.z:=(by linarith [a.k]);have:=a.l j h1;linarith);exact x5 a Z F
  . exact x4 a W h4
 obtain⟨z1,w0,G,f,f1,Y,f0,X⟩ :=v5 (ord:=1) le_rfl l (fun c r2=>by
   obtain⟨e,U,V,_,o,u0,y4,i0,P,p1,_,Q,c0⟩:=b c r2;exact⟨e,U,V,o,u0,y4,i0,P,p1,Q,c0⟩)
 let h:O (a.N+1)->O (a.N+1):=fun z =>eP ((2*(eP.symm z).2)•a.v (g (eP.symm z).1),a.u (g (eP.symm z).1));have r1:∀z∈DW,(eP.symm z).1∈y7:=(by rintro _ ⟨p,s,_,rfl⟩;rw[ePs];exact y5 ⟨p,rfl⟩);have f2:ContinuousOn h DW:=(by have x:ContinuousOn (fun z:O (a.N+1)=>g (eP.symm z).1) DW :=t.comp (cf1.comp eP.symm.continuous).continuousOn r1;exact eP.continuous.comp_continuousOn ((((cc0.mul (cf2.comp eP.symm.continuous)).continuousOn).smul (a.p.comp_continuousOn x)).prodMk (a.c.comp_continuousOn x)))
 have t0:∀z∈DW,h z≠0:=by
  rintro _ ⟨p,s,d,rfl⟩ h0;have h1:=ca eP.symm h0;dsimp only[h] at h1;rw[ePs,ePs,mz,k p] at h1;have y0:(2*s)•a.v p=0:=ca Prod.fst h1;have z0:a.u p=0:=ca Prod.snd h1
  by_cases hs:s=0
  . have y8:a.w p=ε:=(by rw[hs] at d;linarith);have y6:a.w p<=2*a.z:=(by linarith [a.k]);have:=a.l p y6;linarith
  . have y1:a.v p=0:=(smul_eq_zero.mp y0).resolve_left (mul_ne_zero two_ne_zero hs);have y9:a.w p=0:=(a.s p).mpr ((a.t p).mp y1);have v0:0 < s^2:=sq_pos_of_ne_zero hs;linarith
 have p2:∀z∈DW,∃ (r:J) (U:O n->O (a.N+1)) (w:O n),0 < r/\U 0=z/\(∀u∈ball (0:O n) r,U u∈DW)/\
   DA J U 0/\fderiv J U 0 w=h z:=by
  intro z hz;obtain⟨e,U,_,w,o,_,_,i0,P,_,p0,Q,_⟩:=b z hz;exact⟨e,U,w,o,i0,Q,(P.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self o))).differentiableAt (by simp),p0⟩
 exact v6 l G f w0 f1.continuousOn
  Y f0 X h f2 t0 p2
lemma x7 (f:GC n M)(R:RM f){ε:J}(C:CD f R ε)(hg:0 < ε)(qf:2*ε<=f.z)(qk:({p:M|f.w p=ε}:Set M).Nonempty)(hw:∀i,MF Q0 ((SC ({p:M|ε<=f.w p}:Set M)).H i))(qt:∀i,f.N < i->SS ((SC ({p:M|ε<=f.w p}:Set M)).H i))(qu:∑i∈frg (f.N+1),(-1:ℤ)^i *(finrank Q0 ((SC ({p:M|ε<=f.w p}:Set M)).H i):ℤ)=0)(D:ℕ)(vf:f.N+1<=D) :
  let dW:Set M:={p:M|f.w p=ε}
  (∀i≤ D,MF Q0 ((SC dW).H i))/\
  ∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC dW).H i):ℤ)=0:=by
 obtain⟨ql,z5,qm⟩:=x6 f R hg qf;obtain⟨l,hx,w0,_,z9,z4⟩:=x2 f R C qk;rcases R with ⟨vg,_,p0,_,vd,_,_,_,_,X,U,_,_,_,_⟩;rcases C with ⟨η,L,F,qx,Z,_,z0,hj,_,_,u0,Y,t0⟩;intro dW;let W:Set M:={p:M|ε<=f.w p};let y:M->J->M:=fun q u=>p0 (f.j q+u•f.v q);let qe:Set M:={p:M | |f.w p-ε| < L};let eP:=eP f.N;let DW:Set (O (f.N+1)):={z|∃ (p:M) (s:J),s^2=f.w p-ε/\z=eP (f.j p,s)};let v:DW->M:=fun z=>p0 (eP.symm z.1).1;let e:DW->J:=fun z=>(eP.symm z.1).2;have V:Continuous v :=X.comp_continuous (cf1.comp (eP.symm.continuous.comp csv)) (fun z=>by rcases z.2 with ⟨p,s,_,hz⟩;rw[hz,ePs];exact vd ⟨p,rfl⟩);have x:Continuous e:=cf2.comp (eP.symm.continuous.comp csv);have o:∀z:DW,e z^2=f.w (v z)-ε/\z.1=eP (f.j (v z),e z):=fun z=>(by rcases z.2 with ⟨p,s,qv,hz⟩;have h1:v z=p:=(by dsimp only[v];rw[hz,ePs,U]);have h2:e z=s:=(by dsimp only[e];rw[hz,ePs]);rw[h1,h2];exact⟨qv,hz⟩)
 have Q:∀p∈qe,∀r:J,r=f.w p-ε->
   y (l p).1 (F (l p) r)=p:=fun p hp r hr=>by
  have qi:r∈Icc (-L) L:=(by have vb:|f.w p-ε| < L:=hp;rw[hr];exact⟨(abs_lt.mp vb).1.le,(abs_lt.mp vb).2.le⟩);obtain⟨z1,hf⟩:=Y (l p) r qi;obtain⟨h5,y7⟩:=z9 p hp;change y (l p).1 (hx p)=p at y7;have y9:f.w (y (l p).1 (F (l p) r))=f.w (y (l p).1 (hx p)):=(by rw[hf,y7,hr];ring);have qo:F (l p) r=hx p :=(hj (l p).1 (l p).2).injOn ⟨by linarith [z1.1],by linarith [z1.2]⟩ ⟨by linarith [h5.1],by linarith [h5.2]⟩ y9;rw[qo,y7]
 let j:J:=sqrt L;have T:0 < j:=Real.sqrt_pos.mpr Z;have y5:j^2=L:=Real.sq_sqrt Z.le;let b:Set DW:={z|-j < e z};let c:Set DW:={z|e z < j};have f0:iO b:=isOpen_lt cc0 x;have f1:iO c:=isOpen_lt x cc0
 have y0:b∪c=Set.univ:=by
  ext z;simp only[mUn,b,c,mOp,smu,iff_true]
  by_cases h:0<=e z
  . exact Or.inl (by linarith)
  . exact Or.inr (by linarith)
 let d:J->DW->O (f.N+1):=fun t z =>eP (f.j (y (l (v z)).1 (F (l (v z)) (((1-t)*e z)^2))),(1-t)*e z)
 have g:∀z:DW,|e z| < j->∀t∈Icc (0:J) 1,v z∈qe/\((1-t)*e z)^2∈Icc (-L) L/\
   d t z∈DW:=fun z vc t ht=>by
  have z3:e z^2 < L:=(by rw[<-y5,<-sq_abs (e z)];exact sq_lt_sq' (by linarith [abs_nonneg (e z)]) vc);have i1:v z∈qe:=(by change |f.w (v z)-ε| < L;rw[← (o z).1,abs_of_nonneg (sq_nonneg _)];exact z3);have y3:((1-t)*e z)^2<=e z^2:=(by rw[mul_pow];have h1:(1-t)^2<=1:=(by nlinarith [ht.1,ht.2]);exact mul_le_of_le_one_left (sq_nonneg _) h1);have u1:((1-t)*e z)^2∈Icc (-L) L :=⟨by linarith [sq_nonneg ((1-t)*e z)],le_trans y3 z3.le⟩;refine⟨i1,u1,?_⟩;obtain⟨_,y9⟩:=Y (l (v z)) (((1-t)*e z)^2) u1
  exact⟨y (l (v z)).1 (F (l (v z)) (((1-t)*e z)^2)),(1-t)*e z,
   by linarith,rfl⟩
 have z8:Ne0 (Hq0 b W):=by
  let i2:Set b:={z|0<=e z.1};let Hval:uI×b->O (f.N+1):=fun a =>if 0<=e a.2.1 then a.2.1.1 else d a.1.1 a.2.1
  have h7:∀a:uI×b,Hval a∈DW:=fun a=>by
   dsimp only[Hval];split_ifs with p1
   . exact a.2.1.2
   . have y1:|e a.2.1| < j:=abs_lt.mpr ⟨a.2.2,lt_trans (not_le.mp p1) T⟩;exact (g a.2.1 y1 a.1.1 a.1.2).2.2
  have hl:∀a:uI×b,-j < e ⟨Hval a,h7 a⟩:=fun a=>by
   dsimp only[e,Hval];split_ifs with p1
   . exact a.2.2
   . change -j < (eP.symm (d a.1.1 a.2.1)).2;dsimp only[d];rw[ePs];have h1:(1-a.1.1)*e a.2.1>=e a.2.1:=(by nlinarith [a.1.2.1,a.1.2.2,not_le.mp p1]);linarith [show -j < e a.2.1 from a.2.2]
  have r0:Continuous Hval:=by
   let hy:Set (uI×b):={a|0<=e a.2.1};let h3:Set (uI×b):={a|e a.2.1<=0};have qq:IsClosed hy:=isClosed_le cc0 (x.comp (cc1 cf2));have qp:IsClosed h3:=isClosed_le (x.comp (cc1 cf2)) cc0;have qy:hy∪h3=Set.univ:=(by ext a;simp only[mUn,hy,h3,mOp,smu,iff_true];exact le_total _ _);refine x1 qq qp qy ?_ ?_
   . exact (cc1 (cc1 cf2)).continuousOn.congr fun a ha=>by
      dsimp only[Hval];rw[if_pos (show 0<=e a.2.1 from ha)];rfl
   . have f2:∀a∈h3,|e a.2.1| < j:=fun a ha =>
      abs_lt.mpr ⟨a.2.2,lt_of_le_of_lt ha T⟩
     have h4:ContinuousOn (fun a:uI×b=>l (v a.2.1)) h3 :=w0.comp (V.comp (cc1 cf2)).continuousOn
       fun a ha=>(g a.2.1 (f2 a ha) a.1.1 a.1.2).1
     have qb:ContinuousOn (fun a:uI×b =>
       F (l (v a.2.1)) (((1-a.1.1)*e a.2.1)^2)) h3 :=
      u0.comp (h4.prodMk ((((cc0.sub (cc1 cf1)).mul (x.comp (cc1 cf2))).pow 2).continuousOn))
       fun a ha=>⟨smu _,(g a.2.1 (f2 a ha) a.1.1 a.1.2).2.1⟩
     have qz:ContinuousOn (fun a:uI×b=>d a.1.1 a.2.1) h3:=by
      dsimp only[d,y];refine eP.continuous.comp_continuousOn ((f.b.continuous.comp_continuousOn ?_).prodMk (((cc0.sub (cc1 cf1)).mul (x.comp (cc1 cf2))).continuousOn))
      exact X.comp ((f.b.continuous.comp_continuousOn (csv.comp_continuousOn h4)).add (qb.smul (f.p.comp_continuousOn (csv.comp_continuousOn h4))))
       fun a ha=>by
        have y2:=(Y (l (v a.2.1)) (((1-a.1.1)*e a.2.1)^2) (g a.2.1 (f2 a ha) a.1.1 a.1.2).2.1).1;exact z0 _ (l (v a.2.1)).2 _ ⟨by linarith [y2.1],by linarith [y2.2]⟩
     exact qz.congr fun a ha=>by
      dsimp only[Hval];split_ifs with p1
      . have hd:e a.2.1=0:=lA ha p1;have qa:f.w (v a.2.1)=ε:=(by have:=(o a.2.1).1;rw[hd] at this;linarith);dsimp only[d];rw[hd,mZ,zero_pow two_ne_zero,t0];dsimp only[y];rw[zs,az,U,(z4 ⟨v a.2.1,qa⟩).1];have h2:=(o a.2.1).2;rw[hd] at h2;exact h2
      . rfl
  let H:C(uI×b,b) :=
   ⟨fun a=>⟨⟨Hval a,h7 a⟩,hl a⟩,(r0.subtype_mk _).subtype_mk _⟩
  have h0:∀z:b,H (0,z)=z:=fun z=>se (se (by
   change Hval (0,z)=z.1.1;dsimp only[Hval];split_ifs with p1
   . rfl
   . have y1:|e z.1| < j:=abs_lt.mpr ⟨z.2,lt_trans (not_le.mp p1) T⟩;have i1:=(g z.1 y1 0 ⟨le_rfl,zero_le_one⟩).1;change eP (f.j (y (l (v z.1)).1 (F (l (v z.1)) (((1-(0:J))*e z.1)^2))),(1-(0:J))*e z.1)=z.1.1;rw[sZ,oM,Q (v z.1) i1 (e z.1^2) (o z.1).1];exact (o z.1).2.symm))
  have h1:∀z:b,H (1,z)∈i2:=fun z=>by
   change 0<=e ⟨Hval (1,z),_⟩;dsimp only[e,Hval];split_ifs with p1
   . exact p1
   . change 0<=(eP.symm (eP (_,(1-(1:J))*e z.1))).2;rw[ePs,sS,zM]
  have qd:∀w:i2,H (1,w.1)=w.1:=fun w=>se (se (by change Hval (1,w.1)=w.1.1.1;dsimp only[Hval];rw[if_pos (show 0<=e w.1.1 from w.2)]))
  let y6:i2≃ₜW :=
   { toFun:=fun w=>⟨v w.1.1,by change ε<=f.w (v w.1.1);have:=(o w.1.1).1;nlinarith [sq_nonneg (e w.1.1)]⟩
     invFun:=fun p=>⟨⟨⟨eP (f.j p.1,sqrt (f.w p.1-ε)),⟨p.1,sqrt (f.w p.1-ε),Real.sq_sqrt (sub_nonneg.mpr p.2),rfl⟩⟩,
       by change -j < (eP.symm (eP _)).2;rw[ePs];linarith [Real.sqrt_nonneg (f.w p.1-ε)]⟩,
       by change 0<=(eP.symm (eP _)).2;rw[ePs];exact Real.sqrt_nonneg _⟩
     left_inv:=fun w=>se (se (se (by change eP (f.j (v w.1.1),sqrt (f.w (v w.1.1)-ε))=w.1.1.1;rw[← (o w.1.1).1,Real.sqrt_sq w.2,← (o w.1.1).2])))
     right_inv:=fun p=>se (by change p0 (eP.symm (eP (f.j p.1,sqrt (f.w p.1-ε)))).1=p.1;rw[ePs,U])
     continuous_toFun:=cir.mpr (V.comp (cc1 csv))
     continuous_invFun:=cir.mpr (cir.mpr (cir.mpr (eP.continuous.comp ((f.b.continuous.comp csv).prodMk (Real.continuous_sqrt.comp ((f.o.comp csv).sub cc0)))))) }
  exact⟨(v2 H h0 h1 qd).trans (v1 y6)⟩
 have qn:Ne0 (Hq0 c W):=by
  let P:O (f.N+1)->O (f.N+1):=fun z=>eP ((eP.symm z).1,-(eP.symm z).2);have c0:Continuous P :=eP.continuous.comp ((cf1.comp eP.symm.continuous).prodMk (cf2.comp eP.symm.continuous).neg);have h6:∀z:DW,P z.1∈DW:=fun z=>(by rcases z.2 with ⟨p,s,qv,hz⟩;refine⟨p,-s,by rw[neg_sq];exact qv,?_⟩;dsimp only[P];rw[hz,ePs])
  let va:c≃ₜb :=
   { toFun:=fun z=>⟨⟨P z.1.1,h6 z.1⟩,by
      change -j < (eP.symm (P z.1.1)).2;dsimp only[P];rw[ePs];linarith [show e z.1 < j from z.2]⟩
     invFun:=fun z=>⟨⟨P z.1.1,h6 z.1⟩,by
      change (eP.symm (P z.1.1)).2 < j;dsimp only[P];rw[ePs];linarith [show -j < e z.1 from z.2]⟩
     left_inv:=fun z=>se (se (by change P (P z.1.1)=z.1.1;dsimp only[P];rw[ePs,neg_neg,eP.apply_symm_apply]))
     right_inv:=fun z=>se (se (by change P (P z.1.1)=z.1.1;dsimp only[P];rw[ePs,neg_neg,eP.apply_symm_apply]))
     continuous_toFun:=cir.mpr (cir.mpr (c0.comp (cc1 csv)))
     continuous_invFun:=cir.mpr (cir.mpr (c0.comp (cc1 csv))) }
  exact⟨(v1 va).trans (Classical.choice z8)⟩
 have hb:Ne0 (Hq0 (b∩c:Set DW) dW):=by
  let y8:Set (b∩c:Set DW):={z|e z.1=0};have G:∀z:(b∩c:Set DW),|e z.1| < j:=fun z=>abs_lt.mpr ⟨z.2.1,z.2.2⟩
  have y4:∀a:uI×(b∩c:Set DW),
    ⟨d a.1.1 a.2.1,(g a.2.1 (G a.2) a.1.1 a.1.2).2.2⟩∈b∩c:=fun a=>by
   have hv:e ⟨d a.1.1 a.2.1,(g a.2.1 (G a.2) a.1.1 a.1.2).2.2⟩=(1-a.1.1)*e a.2.1:=(by dsimp only[e,d];rw[ePs])
   have y1:|(1-a.1.1)*e a.2.1| < j:=by
    rw[abs_mul,abs_of_nonneg (by linarith [a.1.2.2])]
    calc (1-a.1.1)*|e a.2.1|<=1*|e a.2.1|:=mlr (by linarith [a.1.2.1]) (abs_nonneg _)
      _=|e a.2.1|:=oM _
      _ < j:=G a.2
   have h1:=abs_lt.mp y1;exact⟨by change -j < _;rw[hv];exact h1.1,by change _ < j;rw[hv];exact h1.2⟩
  have h4:Continuous (fun a:uI×(b∩c:Set DW)=>l (v a.2.1)) :=w0.comp_continuous (V.comp (cc1 cf2))
    fun a=>(g a.2.1 (G a.2) a.1.1 a.1.2).1
  have qb:Continuous (fun a:uI×(b∩c:Set DW) =>
    F (l (v a.2.1)) (((1-a.1.1)*e a.2.1)^2)) :=
   u0.comp_continuous (h4.prodMk (((cc0.sub (cc1 cf1)).mul (x.comp (cc1 cf2))).pow 2))
    fun a=>⟨smu _,(g a.2.1 (G a.2) a.1.1 a.1.2).2.1⟩
  have ho:Continuous (fun a:uI×(b∩c:Set DW)=>d a.1.1 a.2.1):=by
   dsimp only[d,y];refine eP.continuous.comp ((f.b.continuous.comp ?_).prodMk ((cc0.sub (cc1 cf1)).mul (x.comp (cc1 cf2))))
   exact X.comp_continuous ((f.b.continuous.comp (cc1 h4)).add (qb.smul (f.p.comp (cc1 h4))))
    fun a=>by
     have y2:=(Y (l (v a.2.1)) (((1-a.1.1)*e a.2.1)^2) (g a.2.1 (G a.2) a.1.1 a.1.2).2.1).1;exact z0 _ (l (v a.2.1)).2 _ ⟨by linarith [y2.1],by linarith [y2.2]⟩
  let H:C(uI×(b∩c:Set DW),(b∩c:Set DW)) :=
   ⟨fun a=>⟨⟨d a.1.1 a.2.1,(g a.2.1 (G a.2) a.1.1 a.1.2).2.2⟩,y4 a⟩,(ho.subtype_mk _).subtype_mk _⟩
  have h0:∀z:(b∩c:Set DW),H (0,z)=z:=fun z=>se (se (by change d 0 z.1=z.1.1;dsimp only[d];rw[sZ,oM,Q (v z.1) (g z.1 (G z) 0 ⟨le_rfl,zero_le_one⟩).1 (e z.1^2) (o z.1).1];exact (o z.1).2.symm));have h1:∀z:(b∩c:Set DW),H (1,z)∈y8:=fun z=>(by change e ⟨d 1 z.1,_⟩=0;dsimp only[e,d];rw[ePs,sS,zM]);have qd:∀w:y8,H (1,w.1)=w.1:=fun w=>se (se (by change d 1 w.1.1=w.1.1.1;have hd:e w.1.1=0:=w.2;have qa:f.w (v w.1.1)=ε:=(by have:=(o w.1.1).1;rw[hd] at this;linarith);dsimp only[d];rw[sS,zM,zero_pow two_ne_zero,t0];dsimp only[y];rw[zs,az,U,(z4 ⟨v w.1.1,qa⟩).1];have h2:=(o w.1.1).2;rw[hd] at h2;exact h2.symm))
  let p2:y8≃ₜdW :=
   { toFun:=fun w=>⟨v w.1.1,by change f.w (v w.1.1)=ε;have:=(o w.1.1).1;rw[show e w.1.1=0 from w.2] at this;linarith⟩
     invFun:=fun q=>⟨⟨⟨eP (f.j q.1,0),⟨q.1,0,by rw[show f.w q.1=ε from q.2,sS,zero_pow two_ne_zero],rfl⟩⟩,⟨by change -j < (eP.symm (eP _)).2;rw[ePs];linarith,
        by change (eP.symm (eP _)).2 < j;rw[ePs];exact T⟩⟩,
       by change (eP.symm (eP _)).2=0;rw[ePs]⟩
     left_inv:=fun w=>se (se (se (by change eP (f.j (v w.1.1),0)=w.1.1.1;have h2:=(o w.1.1).2;rw[w.2] at h2;exact h2.symm)))
     right_inv:=fun q=>se (by change p0 (eP.symm (eP (f.j q.1,0))).1=q.1;rw[ePs,U])
     continuous_toFun:=cir.mpr (V.comp (cc1 csv))
     continuous_invFun:=cir.mpr (cir.mpr (cir.mpr (eP.continuous.comp ((f.b.continuous.comp csv).prodMk cc0)))) }
  exact⟨(v2 H h0 h1 qd).trans (v1 p2)⟩
 obtain⟨qr,r1,_⟩:=u9 (Classical.choice z8);obtain⟨qs,r2,_⟩:=u9 (Classical.choice qn);obtain⟨qj,i0,_⟩:=u9 (Classical.choice hb);have z6:∀i,MF Q0 ((SC b).H i):=fun i=>(r1 i).mpr (hw i);have z7:∀i,MF Q0 ((SC c).H i):=fun i=>(r2 i).mpr (hw i);have x9:∀i,MF Q0 ((SC (b∩c:Set DW)).H i):=fun i =>u7 f0 f1 y0 i (ql (i+1)) (z6 i) (z7 i);have hq:SS ((SC DW).H (D+1)):=z5 (D+1) (by omega);obtain⟨_,ve⟩:=m8 f0 f1 y0 D (fun k _=>z6 k) (fun k _=>z7 k) (fun k _=>x9 k) hq
 have hh:∑k∈frg (D+1),(-1:ℤ)^k*(finrank Q0 ((SC DW).H k):ℤ)=0:=by
  rw[<-qm];symm;refine sum_subset (range_mono (by omega)) fun k hk qc=>?_;have qw:f.N+1 < k:=(by rw[mRg] at hk qc;omega)
  haveI:SS ((SC DW).H k):=z5 k qw
  rw[fZs];simp
 have z2:∑k∈frg (D+1),(-1:ℤ)^k*(finrank Q0 ((SC W).H k):ℤ)=0:=by
  rw[<-qu];symm;refine sum_subset (range_mono (by omega)) fun k hk qc=>?_;have qw:f.N < k:=(by rw[mRg] at hk qc;omega)
  haveI:SS ((SC W).H k):=qt k qw
  rw[fZs];simp
 have qg:∑k∈frg (D+1),(-1:ℤ)^k*(finrank Q0 ((SC b).H k):ℤ)=0:=(by simp_rw[qr];exact z2);have qh:∑k∈frg (D+1),(-1:ℤ)^k*(finrank Q0 ((SC c).H k):ℤ)=0:=(by simp_rw[qs];exact z2);refine⟨fun i _=>(i0 i).mp (x9 i),?_⟩;have v0:∑k∈frg (D+1),(-1:ℤ)^k*(finrank Q0 ((SC (b∩c:Set DW)).H k):ℤ)=0:=(by linarith [ve,hh,qg,qh]);simp_rw[qj] at v0;exact v0
lemma x8 (S:AffineSubspace J (O n))(x:0 < finrank J S.direction)(o:finrank J S.direction < n)(g:InvAff n M S) :
  ∃w:GC n M,w.S=S:=by
 obtain⟨x0,hx1,N,r,Xc,j,y,xR,e0,he0p,e,c,hrc,hxrc,hrn,hr0,b,hrp,he0l,hcr,hlq⟩ :=u5 S x o g;let a:O N≃L[J](Fin N->J):=eE (Fin N) J;let iE:M->O N:=fun p=>a.symm (r p);let xE:M->O N:=fun p=>a.symm (j p)
 refine⟨⟨S,x,o,g,x0,hx1,N,iE,Xc,xE,y,xR,e0,he0p,a.symm.toHomeomorph.isClosedEmbedding.comp e,a.symm.continuous.comp c,hrc,hxrc,hrn,hr0,
  fun p=>by simp only[xE,map_eq_zero_iff _ a.symm.injective,b],
  hrp,he0l,fun q=>?_,hlq⟩,rfl⟩
 obtain⟨f,k,u,s⟩:=hcr q;refine⟨a.symm.contDiff.comp_contDiffOn f,k,u,fun p hp=>?_⟩;obtain⟨l,t,i,v⟩:=s p hp;have h:DA J (r∘cMs n q) (chM n q p) :=(f.contDiffAt ((chM n q).open_target.mem_nhds ((chM n q).map_source hp))).differentiableAt (by simp)
 have d:fderiv J (iE∘cMs n q) (chM n q p) =
   a.symm.toContinuousLinearMap.comp (fderiv J (r∘cMs n q) (chM n q p)):=by
  have z:iE∘cMs n q=a.symm∘(r∘cMs n q):=rfl;rw[z,fderiv_comp _ a.symm.differentiableAt h,a.symm.fderiv]
 refine⟨?_,?_,i,v⟩
 . rw[d];exact a.symm.injective.comp l
 . rw[d,clca,<-t];rfl
lemma chern_affine_localization :
  OMA.R_wp_chern_s_conjecture_affine_geometry_R1.H1:=by
 intro n M _ _ _ _ _ _ S k hk z4 x9 Z N;obtain⟨Y,G,d⟩:=t7 (S:=S) hk x9;refine⟨Y,G,d,?_⟩;obtain⟨a,s⟩:=x8 S hk z4 x9;let Zset:Set M:={p:M|chM n p p∈a.S}
 by_cases y0:Zset.Nonempty
 . obtain⟨z3,z0⟩:=y0;obtain⟨e,p2⟩:=a.r;obtain⟨R⟩:=v7 a;obtain⟨h7,g,j,P⟩:=w5 a R;let L:J:=min (a.z/2) (min (g/2) (a.w e/2));have f:0 < L:=lt_min (half_pos a.k) (lt_min (half_pos j) (half_pos p2));have b:2*L<=a.z:=(by have:=min_le_left (a.z/2) (min (g/2) (a.w e/2));linarith);have w0:2*L<=g:=(by have:=(min_le_right (a.z/2) _).trans (min_le_left (g/2) (a.w e/2));linarith);have t:L < a.w e:=(by have:=(min_le_right (a.z/2) _).trans (min_le_right (g/2) (a.w e/2));linarith);have F:({p:M|a.w p=L}:Set M).Nonempty:=(by have y5:_root_.IsPreconnected (a.w '' Set.univ) :=isPreconnected_univ.image a.w a.o.continuousOn;have v0:(0:J)∈a.w '' Set.univ:=⟨z3,trivial,(a.s z3).mpr z0⟩;have u1:a.w e∈a.w '' Set.univ:=⟨e,trivial,rfl⟩;rcases y5.Icc_subset v0 u1 ⟨f.le,t.le⟩ with ⟨q,_,hq⟩;exact⟨q,hq⟩);obtain⟨C⟩:=w9 a R f b;let W:Set M:={p:M|L<=a.w p};let dW:Set M:={p:M|a.w p=L};let c0:Set M:={p:M|a.w p < L+C.δ₀};let p1:Set M:={p:M|L-C.δ₀ < a.w p};obtain⟨y7,h3,i0,h6,i1⟩ :=x3 a R C f b F;let D:ℕ:=max n (a.N+1);have z7:a.N+1<=D:=le_max_right _ _;have z6:n<=D:=le_max_left _ _;obtain⟨h4,h5⟩ :=x7 a R C f b F i0 h6 i1 D z7;have y8:Ne0 (Hq0 c0 Zset) :=P (L+C.δ₀) (by linarith [C.hδ₀_pos]) (by linarith [C.hδ₀_lt]);have X:iO c0:=isOpen_lt a.o cc0;have V:iO p1:=isOpen_lt cc0 a.o
   have u0:c0∪p1=Set.univ:=by
    ext p;simp only[mUn,c0,p1,mOp,smu,iff_true]
    by_cases h:a.w p<=L
    . exact Or.inl (by linarith [C.hδ₀_pos])
    . exact Or.inr (by linarith [C.hδ₀_pos])
   obtain⟨y4,v,_⟩:=u9 (Classical.choice y8);obtain⟨y3,u,_⟩:=u9 (Classical.choice y7);obtain⟨r0,o,_⟩:=u9 (Classical.choice h3);have t0:SS ((SC M).H (D+1)) :=s8 (by omega : 1<=n) M (D+1) (by omega);obtain⟨_,y9⟩:=m8 X V u0 D (fun i _=>(v i).mpr (h7 i)) (fun i _=>(u i).mpr (i0 i)) (fun i hi=>(o i).mpr (h4 i hi)) t0;have f0:∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC p1).H i):ℤ)=0:=(by change ∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC ({p:M|L-C.δ₀ < a.w p}:Set M)).H i):ℤ)=0;simp_rw[y3];rw[<-i1];symm;refine sum_subset (range_mono (by omega)) fun i hi z1=>?_;have z5:a.N < i:=(by rw[mRg] at hi z1;omega);have:SS ((SC W).H i):=h6 i z5;rw[fZs];simp);have Q:∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC (c0∩p1:Set M)).H i):ℤ)=0:=(by change ∑i∈frg (D+1),(-1:ℤ)^i *(finrank Q0 ((SC (({p:M|a.w p < L+C.δ₀}∩{p:M|L-C.δ₀ < a.w p}:Set M))).H i):ℤ)=0;simp_rw[r0];exact h5)
   have f1:∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC c0).H i):ℤ) =
     ∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC Zset).H i):ℤ):=by
    simp_rw[y4]
   have r : ∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC M).H i):ℤ) =
     ∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC Zset).H i):ℤ):=by
    linarith [y9,f0,Q,f1]
   let U:CCp Z->Set Z:=fun c=>{z:Z|cMk z=c};have x:∀c:CCp Z,IsClosed (U c):=fun c=>(by have y6:ICp (U c):=ick.mpr (d c).1;exact y6.isClosed)
   have f2:∀c:CCp Z,iO (U c):=fun c=>by
    have r1:(U c)ᶜ=⋃c'∈(univ.erase c:Fs (CCp Z)),U c':=by
     ext z;simp only[mCp,miU,mer,mu,and_true,U,mOp];constructor
     . intro p0;exact⟨cMk z,p0,rfl⟩
     . rintro⟨c',p0,rfl⟩;exact p0
    apply isClosed_compl_iff.mp;rw[r1];exact isClosed_biUnion_finset fun c' _=>x c'
   have h0:Pairwise fun y2 y1:CCp Z=>Disjoint (U y2) (U y1):=fun y2 y1 p0 =>Set.disjoint_left.mpr fun z h1 h2=>p0 (h1.symm.trans h2);have r2:∀z:Z,∃c:CCp Z,z∈U c:=fun z=>⟨cMk z,rfl⟩
   have T:Zset≃ₜZ :=
    { toFun:=fun z=>⟨z.1,by rw[<-s];exact z.2⟩
      invFun:=fun z=>⟨z.1,by change chM n z.1 z.1∈a.S;rw[s];exact z.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      continuous_toFun:=cir.mpr csv
      continuous_invFun:=cir.mpr csv }
   have l:∀i:ℕ,finrank Q0 ((SC Zset).H i) =
     ∑c:CCp Z,finrank Q0 ((SC (N c)).H i):=fun i=>by
    have w:=SC.he (v1 T) i;have i2:=SC.hp U f2 h0 r2 i;have:MF Q0 ((SC Zset).H i):=h7 i;have:MF Q0 ((SC Z).H i):=Module.Finite.equiv w;have:∀c:CCp Z,MF Q0 ((SC (U c)).H i):=fun c =>Module.Finite.of_surjective ((LinearMap.proj (R:=Q0) c).comp i2.toLinearMap) ((Function.surjective_eval c).comp i2.surjective);rw[w.finrank_eq,i2.finrank_eq,Module.finrank_pi_fintype];rfl
   rw[u8 z6 (fun i hi=>s8 (by omega : 1<=n) M i hi),r]
   have z2:∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC Zset).H i):ℤ) =
     ∑c:CCp Z,∑i∈frg (D+1),(-1:ℤ)^i*(finrank Q0 ((SC (N c)).H i):ℤ):=by
    simp_rw[l,Nat.cast_sum,mul_sum];exact sum_comm
   rw[z2];refine fsc rfl fun c _=>?_;have:CompactSpace (N c):=(d c).1
   letI:ChartedSpace (O k) (N c):=G c
   exact (u8 (by omega : k<=D) (fun i hi=>s8 (by omega : 1<=k) (N c) i hi)).symm
 ·
  have y:∀p:M,chM n p p∉a.S:=fun p hp=>y0 ⟨p,hp⟩;rw[v8 a y];have:IsEmpty Z:=⟨fun z=>y z.1 (by rw[s];exact z.2)⟩
  have:IsEmpty (CCp Z):=⟨fun c=>by
   obtain⟨z,_⟩:=ConnectedComponents.surjective_coe c;exact IsEmpty.false z⟩
  simp
end DoubleAndMain
end
end ChernProof
theorem OMA.solution : OMA.R_wp_chern_s_conjecture_affine_geometry_R1.H1 := chern_affine_localization
