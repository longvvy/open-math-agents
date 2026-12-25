-- Credit: @longvvy
import OMAReductions.R_mo_373281_R1
open scoped BigOperators
namespace ChernOdd
private lemma _sCM {α : Type*} {s t : Set α} (h : s ⊆ t) : tᶜ ⊆ sᶜ := Set.compl_subset_compl.mpr h
private lemma _sSM {α : Type*} {a : α} {s : Set α} (h : a ∈ s) : {a} ⊆ s := Set.singleton_subset_iff.mpr h
private lemma _sUL {α : Type*} {s t : Set α} : s ⊆ s ∪ t := Set.subset_union_left
private lemma _sUR {α : Type*} {s t : Set α} : t ⊆ s ∪ t := Set.subset_union_right
private lemma _iSL {α : Type*} {s t : Set α} : s ∩ t ⊆ s := Set.inter_subset_left
private lemma _iSR {α : Type*} {s t : Set α} : s ∩ t ⊆ t := Set.inter_subset_right
private lemma _iSI {α : Type*} {s₁ s₂ t₁ t₂ : Set α} (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) : s₁ ∩ s₂ ⊆ t₁ ∩ t₂ := Set.inter_subset_inter h₁ h₂
private lemma _fMS {α M : Type*} [Zero M] {f : α →₀ M} {a : α} (h : a ∈ f.support) : f a ≠ 0 := Finsupp.mem_support_iff.mp h
private lemma _lCF {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {f g : M →ₗ[R] N} (h : f = g) (x : M) : f x = g x := LinearMap.congr_fun h x
private lemma _sAM {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) {x y : M} (hx : x ∈ p) (hy : y ∈ p) : x + y ∈ p := p.add_mem hx hy
structure Cpx (R:Type) [CommRing R] where
 obj : ℕ → Type
 [add:∀ n,AddCommGroup (obj n)]
 [mod:∀ n,Module R (obj n)]
 d:∀ n,obj (n+1) →ₗ[R] obj n
 dd:∀ n,(d n).comp (d (n+1))=0
instance {R : Type} [CommRing R] (C : Cpx R) (n : ℕ) : AddCommGroup (C.obj n) := C.add n
instance {R : Type} [CommRing R] (C : Cpx R) (n : ℕ) : Module R (C.obj n) := C.mod n
namespace Cpx
variable {R : Type} [CommRing R]
lemma d_d (C:Cpx R) (n : ℕ) (x:C.obj (n+2)):C.d n (C.d (n+1) x)=0 :=
 _lCF (C.dd n) x
def Z (C:Cpx R):∀ n,Submodule R (C.obj n)
 | 0 => ⊤
 | k+1=>LinearMap.ker (C.d k)
def B (C:Cpx R) (n : ℕ):Submodule R (C.obj n) :=
 LinearMap.range (C.d n)
lemma B_le_Z (C:Cpx R):∀ n,C.B n ≤ C.Z n
 | 0=>le_top
 | k+1=>by
   rintro _ ⟨x,rfl⟩
   exact C.d_d k x
abbrev H (C:Cpx R) (n : ℕ):Type :=
 C.Z n ⧸ (C.B n).comap (C.Z n).subtype
instance (C:Cpx R) (n : ℕ):AddCommGroup (C.H n) :=
 Submodule.Quotient.addCommGroup _
instance (C:Cpx R) (n : ℕ):Module R (C.H n) :=
 Submodule.Quotient.module _
def mkH (C:Cpx R) (n : ℕ) (x:C.obj n) (hx:x ∈ C.Z n):C.H n :=
 Submodule.Quotient.mk ⟨x,hx⟩
lemma mkH_eq_zero_iff (C:Cpx R) (n : ℕ) (x:C.obj n) (hx:x ∈ C.Z n) :
   C.mkH n x hx=0 ↔ x ∈ C.B n:=by
 exact Submodule.Quotient.mk_eq_zero _
lemma mkH_add (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n (x+y) ((C.Z n).add_mem hx hy)=C.mkH n x hx+C.mkH n y hy:=rfl
lemma mkH_sub (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n (x - y) ((C.Z n).sub_mem hx hy)=C.mkH n x hx - C.mkH n y hy:=rfl
lemma mkH_smul (C:Cpx R) (n : ℕ) (r:R) (x:C.obj n) (hx:x ∈ C.Z n) :
   C.mkH n (r • x) ((C.Z n).smul_mem r hx)=r • C.mkH n x hx:=rfl
lemma _co (C:Cpx R) (n : ℕ) :
   C.mkH n 0 (C.Z n).zero_mem=0:=rfl
lemma mkH_eq_mkH_iff (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n x hx=C.mkH n y hy ↔ x - y ∈ C.B n:=by
 rw [← sub_eq_zero,← mkH_sub,mkH_eq_zero_iff]
lemma H_ind {C : Cpx R} {n : ℕ} {P : C.H n → Prop} (c : C.H n)
   (h:∀ x hx,P (C.mkH n x hx)):P c :=
 Quotient.inductionOn' c fun ⟨x,hx⟩=>h x hx
structure Hom (C D:Cpx R) where
 f:∀ n,C.obj n →ₗ[R] D.obj n
 comm:∀ n (x:C.obj (n+1)),f n (C.d n x)=D.d n (f (n+1) x)
lemma Hom.ext {C D : Cpx R} {g h : Hom C D} (hf : g.f = h.f) : g = h := by cases g; cases h; simp_all
namespace Hom
def id (C:Cpx R):Hom C C where
 f _:=LinearMap.id
 comm _ _:=rfl
def comp {C D E : Cpx R} (g : Hom D E) (f : Hom C D) : Hom C E where
 f n:=(g.f n).comp (f.f n)
 comm n x:=by simp [f.comm,g.comm]
def zero (C D:Cpx R):Hom C D where
 f _:=0
 comm _ _:=by simp
lemma map_Z {C D : Cpx R} (φ : Hom C D) : ∀ n {x}, x ∈ C.Z n → φ.f n x ∈ D.Z n
 | 0,_,_=>trivial
 | k+1,x,hx=>by
   change D.d k (φ.f (k+1) x)=0
   rw [← φ.comm k x,hx,map_zero]
lemma map_B {C D : Cpx R} (φ : Hom C D) (n : ℕ) {x} (hx : x ∈ C.B n) : φ.f n x ∈ D.B n := by
 rcases hx with ⟨y,rfl⟩
 exact ⟨φ.f (n+1) y,(φ.comm n y).symm⟩
def mapH {C D : Cpx R} (φ : Hom C D) (n : ℕ) : C.H n →ₗ[R] D.H n :=
 Submodule.mapQ _ _
   ((φ.f n).restrict fun _ hx => φ.map_Z n hx)
   (by rintro ⟨x,hx⟩ hx';exact φ.map_B n hx')
@[simp]
lemma mapH_mkH {C D : Cpx R} (φ : Hom C D) (n : ℕ) (x : C.obj n) (hx : x ∈ C.Z n) :
   φ.mapH n (C.mkH n x hx)=D.mkH n (φ.f n x) (φ.map_Z n hx):=rfl
@[simp]
lemma mapH_id (C:Cpx R) (n : ℕ):(id C).mapH n=LinearMap.id:=by
 apply LinearMap.ext;intro c;induction c using H_ind;rfl
lemma mapH_comp {C D E : Cpx R} (g : Hom D E) (f : Hom C D) (n : ℕ) :
   (comp g f).mapH n=(g.mapH n).comp (f.mapH n):=by
 apply LinearMap.ext;intro c;induction c using H_ind;rfl
end Hom
def QuasiIso {C D : Cpx R} (φ : Hom C D) : Prop :=
 ∀ n,Function.Bijective (φ.mapH n)
structure Homotopy {C D : Cpx R} (f g : Hom C D) where
 s:∀ n,C.obj n →ₗ[R] D.obj (n+1)
 zero:∀ x:C.obj 0,D.d 0 (s 0 x)=f.f 0 x - g.f 0 x
 succ:∀ (n : ℕ) (x:C.obj (n+1)),
   D.d (n+1) (s (n+1) x)+s n (C.d n x)=f.f (n+1) x - g.f (n+1) x
lemma Homotopy.mapH_eq {C D : Cpx R} {f g : Hom C D} (ht : Homotopy f g) (n : ℕ) :
   f.mapH n=g.mapH n:=by
 apply LinearMap.ext;intro c
 induction c using H_ind with
 | h x hx =>
   rw [Hom.mapH_mkH,Hom.mapH_mkH,mkH_eq_mkH_iff]
   cases n with
   | zero=>exact ⟨ht.s 0 x,ht.zero x⟩
   | succ k =>
     refine ⟨ht.s (k+1) x,?_⟩
     have h:=ht.succ k x
     rw [hx,map_zero,add_zero] at h
     exact h
structure HomotopyEquiv (C D:Cpx R) where
 toFun:Hom C D
 invFun:Hom D C
 left_inv:Homotopy (invFun.comp toFun) (Hom.id C)
 right_inv:Homotopy (toFun.comp invFun) (Hom.id D)
lemma HomotopyEquiv.quasiIso {C D : Cpx R} (e : HomotopyEquiv C D) : QuasiIso e.toFun := by
 intro n
 refine ⟨Function.HasLeftInverse.injective ⟨e.invFun.mapH n,fun c => ?_⟩,
   Function.HasRightInverse.surjective ⟨e.invFun.mapH n,fun c => ?_⟩⟩
 · have h:=_lCF (e.left_inv.mapH_eq n) c
   rwa [Hom.mapH_comp,Hom.mapH_id] at h
 · have h:=_lCF (e.right_inv.mapH_eq n) c
   rwa [Hom.mapH_comp,Hom.mapH_id] at h
structure SES (A B C:Cpx R) where
 i:Hom A B
 p:Hom B C
 i_inj:∀ n,Function.Injective (i.f n)
 p_surj:∀ n,Function.Surjective (p.f n)
 exact:∀ n,LinearMap.range (i.f n)=LinearMap.ker (p.f n)
namespace SES
variable {A B C : Cpx R} (S : SES A B C)
lemma p_comp_i (n : ℕ) (a:A.obj n):S.p.f n (S.i.f n a)=0:=by
 have:S.i.f n a ∈ LinearMap.range (S.i.f n):=⟨a,rfl⟩
 rw [S.exact n] at this
 exact this
lemma exists_lift_d (n : ℕ) (b:B.obj (n+1)) (hb:S.p.f (n+1) b ∈ C.Z (n+1)) :
   ∃ a:A.obj n,S.i.f n a=B.d n b:=by
 have hmem:B.d n b ∈ LinearMap.ker (S.p.f n):=by
   change S.p.f n (B.d n b)=0
   rw [S.p.comm n b]
   exact hb
 rw [← S.exact n] at hmem
 exact hmem
lemma lift_mem_Z (n : ℕ) (b:B.obj (n+1)) (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   a ∈ A.Z n:=by
 cases n with
 | zero=>trivial
 | succ k =>
   change A.d k a=0
   apply S.i_inj k
   rw [S.i.comm k a,ha,B.d_d k b,map_zero]
private noncomputable def deltaRawFun (n : ℕ) (z:C.Z (n+1)):A.H n :=
 let b:=(S.p_surj (n+1) z.1).choose
 let hb:S.p.f (n+1) b ∈ C.Z (n+1):=by
   rw [(S.p_surj (n+1) z.1).choose_spec];exact z.2
 let a:=(S.exists_lift_d n b hb).choose
 A.mkH n a (S.lift_mem_Z n b a (S.exists_lift_d n b hb).choose_spec)
private lemma deltaRawFun_eq (n : ℕ) (z:C.obj (n+1)) (hz:z ∈ C.Z (n+1))
   (b:B.obj (n+1)) (hb:S.p.f (n+1) b=z)
   (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   S.deltaRawFun n ⟨z,hz⟩=A.mkH n a (S.lift_mem_Z n b a ha):=by
 dsimp only [deltaRawFun]
 have hb':S.p.f (n+1) (S.p_surj (n+1) z).choose=z :=
   (S.p_surj (n+1) z).choose_spec
 have hbZ':S.p.f (n+1) (S.p_surj (n+1) z).choose ∈ C.Z (n+1):=by
   rw [hb'];exact hz
 have ha':S.i.f n (S.exists_lift_d n (S.p_surj (n+1) z).choose hbZ').choose =
     B.d n (S.p_surj (n+1) z).choose :=
   (S.exists_lift_d n (S.p_surj (n+1) z).choose hbZ').choose_spec
 rw [mkH_eq_mkH_iff]
 have hdiff:(S.p_surj (n+1) z).choose - b ∈ LinearMap.ker (S.p.f (n+1)):=by
   change S.p.f (n+1) ((S.p_surj (n+1) z).choose - b)=0
   rw [map_sub,hb',hb,sub_self]
 rw [← S.exact (n+1)] at hdiff
 rcases hdiff with ⟨u,hu⟩
 refine ⟨u,S.i_inj n ?_⟩
 rw [S.i.comm n u,hu,map_sub,map_sub,ha',ha]
noncomputable def delta (n : ℕ):C.H (n+1) →ₗ[R] A.H n :=
 let raw:C.Z (n+1) →ₗ[R] A.H n :=
   { toFun := S.deltaRawFun n
     map_add':=fun z₁ z₂ => by
       rcases S.p_surj (n+1) z₁.1 with ⟨b₁,h1⟩
       rcases S.p_surj (n+1) z₂.1 with ⟨b₂,h2⟩
       rcases S.exists_lift_d n b₁ (by rw [h1];exact z₁.2) with ⟨a₁,ha₁⟩
       rcases S.exists_lift_d n b₂ (by rw [h2];exact z₂.2) with ⟨a₂,ha₂⟩
       change S.deltaRawFun n ⟨z₁.1+z₂.1,_⟩=_
       rw [S.deltaRawFun_eq n z₁.1 z₁.2 b₁ h1 a₁ ha₁,
           S.deltaRawFun_eq n z₂.1 z₂.2 b₂ h2 a₂ ha₂,
           S.deltaRawFun_eq n (z₁.1+z₂.1) ((C.Z (n+1)).add_mem z₁.2 z₂.2)
             (b₁ + b₂) (by rw [map_add,h1,h2]) (a₁ + a₂) (by rw [map_add,map_add,ha₁,ha₂]),
           mkH_add]
     map_smul':=fun r z=>by
       rcases S.p_surj (n+1) z.1 with ⟨b,h⟩
       rcases S.exists_lift_d n b (by rw [h];exact z.2) with ⟨a,ha⟩
       change S.deltaRawFun n ⟨r • z.1,_⟩=r • S.deltaRawFun n z
       rw [S.deltaRawFun_eq n z.1 z.2 b h a ha,
           S.deltaRawFun_eq n (r • z.1) ((C.Z (n+1)).smul_mem r z.2)
             (r • b) (by rw [map_smul,h]) (r • a) (by rw [map_smul,map_smul,ha]),
           mkH_smul] }
 Submodule.liftQ _ raw (by
   rintro ⟨z,hz⟩ hz'
   rcases hz' with ⟨y,rfl⟩
   change S.deltaRawFun n ⟨C.d (n+1) y,hz⟩=0
   rcases S.p_surj (n+2) y with ⟨w,hw⟩
   rw [S.deltaRawFun_eq n (C.d (n+1) y) hz (B.d (n+1) w)
     (by rw [S.p.comm (n+1) w,hw]) 0 (by rw [map_zero,B.d_d n w])]
   rfl)
lemma delta_mkH (n : ℕ) (z:C.obj (n+1)) (hz:z ∈ C.Z (n+1))
   (b:B.obj (n+1)) (hb:S.p.f (n+1) b=z)
   (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   S.delta n (C.mkH (n+1) z hz)=A.mkH n a (S.lift_mem_Z n b a ha) :=
 S.deltaRawFun_eq n z hz b hb a ha
lemma exact_B (n : ℕ):LinearMap.range (S.i.mapH n)=LinearMap.ker (S.p.mapH n):=by
 ext c
 induction c using H_ind with
 | h b hb =>
   constructor
   · rintro ⟨a,ha⟩
     induction a using H_ind with
     | h x hx =>
       rw [LinearMap.mem_ker,← ha,Hom.mapH_mkH,Hom.mapH_mkH,mkH_eq_zero_iff,S.p_comp_i]
       exact (C.B n).zero_mem
   · intro hc
     rw [LinearMap.mem_ker,Hom.mapH_mkH,mkH_eq_zero_iff] at hc
     rcases hc with ⟨y,hy⟩
     rcases S.p_surj (n+1) y with ⟨w,hw⟩
     have hdiff:b - B.d n w ∈ LinearMap.ker (S.p.f n):=by
       change S.p.f n (b - B.d n w)=0
       rw [map_sub,S.p.comm n w,hw,hy,sub_self]
     rw [← S.exact n] at hdiff
     rcases hdiff with ⟨a,ha⟩
     have haZ:a ∈ A.Z n:=by
       cases n with
       | zero=>trivial
       | succ k =>
         change A.d k a=0
         apply S.i_inj k
         rw [S.i.comm k a,ha,map_sub,hb,B.d_d k w,sub_self,map_zero]
     refine ⟨A.mkH n a haZ,?_⟩
     rw [Hom.mapH_mkH,mkH_eq_mkH_iff,ha]
     exact ⟨-w,by simp [map_neg]⟩
lemma exact_C (n : ℕ):LinearMap.range (S.p.mapH (n+1))=LinearMap.ker (S.delta n):=by
 ext c
 induction c using H_ind with
 | h z hz =>
   constructor
   · rintro ⟨b,hb⟩
     induction b using H_ind with
     | h x hx =>
       rw [LinearMap.mem_ker,← hb,Hom.mapH_mkH,S.delta_mkH n _ _ x rfl 0 (by rw [map_zero,hx])]
       rfl
   · intro hc
     rw [LinearMap.mem_ker] at hc
     rcases S.p_surj (n+1) z with ⟨b,hb⟩
     rcases S.exists_lift_d n b (by rw [hb];exact hz) with ⟨a,ha⟩
     rw [S.delta_mkH n z hz b hb a ha,mkH_eq_zero_iff] at hc
     rcases hc with ⟨u,hu⟩
     have hbZ:b - S.i.f (n+1) u ∈ B.Z (n+1):=by
       change B.d n (b - S.i.f (n+1) u)=0
       rw [map_sub,← S.i.comm n u,hu,ha,sub_self]
     refine ⟨B.mkH (n+1) (b - S.i.f (n+1) u) hbZ,?_⟩
     rw [Hom.mapH_mkH,mkH_eq_mkH_iff]
     convert (C.B (n+1)).zero_mem using 1
     rw [map_sub,hb,S.p_comp_i,sub_zero,sub_self]
lemma exact_A (n : ℕ):LinearMap.range (S.delta n)=LinearMap.ker (S.i.mapH n):=by
 ext c
 induction c using H_ind with
 | h a ha =>
   constructor
   · rintro ⟨z,hz⟩
     induction z using H_ind with
     | h w hw =>
       rcases S.p_surj (n+1) w with ⟨b,hb⟩
       rcases S.exists_lift_d n b (by rw [hb];exact hw) with ⟨a',ha'⟩
       rw [S.delta_mkH n w hw b hb a' ha'] at hz
       rw [LinearMap.mem_ker,← hz,Hom.mapH_mkH,mkH_eq_zero_iff]
       exact ⟨b,ha'.symm⟩
   · intro hc
     rw [LinearMap.mem_ker,Hom.mapH_mkH,mkH_eq_zero_iff] at hc
     rcases hc with ⟨b,hb⟩
     have hz:S.p.f (n+1) b ∈ C.Z (n+1):=by
       change C.d n (S.p.f (n+1) b)=0
       rw [← S.p.comm n b,hb,S.p_comp_i]
     exact ⟨C.mkH (n+1) (S.p.f (n+1) b) hz,S.delta_mkH n _ hz b rfl a hb.symm⟩
lemma p_mapH_zero_surj:Function.Surjective (S.p.mapH 0):=by
 intro c
 induction c using H_ind with
 | h z _ =>
   rcases S.p_surj 0 z with ⟨b,hb⟩
   have hbZ:b ∈ B.Z 0:=trivial
   exact ⟨B.mkH 0 b hbZ,by rw [Hom.mapH_mkH];congr 1⟩
lemma delta_nat {A' B' C' : Cpx R} (S' : SES A' B' C')
   (fA:Hom A A') (fB:Hom B B') (fC:Hom C C')
   (hi:∀ n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))
   (hp:∀ n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))
   (n : ℕ) :
   (fA.mapH n).comp (S.delta n)=(S'.delta n).comp (fC.mapH (n+1)):=by
 apply LinearMap.ext;intro c
 induction c using H_ind with
 | h z hz =>
   rcases S.p_surj (n+1) z with ⟨b,hb⟩
   rcases S.exists_lift_d n b (by rw [hb];exact hz) with ⟨a,ha⟩
   simp only [LinearMap.comp_apply]
   rw [S.delta_mkH n z hz b hb a ha,Hom.mapH_mkH,Hom.mapH_mkH]
   symm
   exact S'.delta_mkH n (fC.f (n+1) z) (fC.map_Z (n+1) hz)
     (fB.f (n+1) b) (by rw [← hp (n+1) b,hb])
     (fA.f n a) (by rw [← hi n a,ha,fB.comm n b])
end SES
structure SubCpx (C:Cpx R) where
 sub:∀ n,Submodule R (C.obj n)
 d_mem : ∀ n {x}, x ∈ sub (n + 1) → C.d n x ∈ sub n
namespace SubCpx
variable {C : Cpx R} (S : SubCpx C)
def toCpx:Cpx R where
 obj n:=S.sub n
 d n:=(C.d n).restrict fun _ hx=>S.d_mem n hx
 dd n:=by ext x;exact C.d_d n x.1
def incl:Hom S.toCpx C where
 f n:=(S.sub n).subtype
 comm _ _:=rfl
def quotCpx:Cpx R where
 obj n:=C.obj n ⧸ S.sub n
 d n:=Submodule.mapQ (S.sub (n+1)) (S.sub n) (C.d n) (fun _ hx=>S.d_mem n hx)
 dd n:=by
   apply LinearMap.ext;intro x
   refine Quotient.inductionOn' x fun y => ?_
   change Submodule.Quotient.mk (C.d n (C.d (n+1) y))=0
   rw [C.d_d n y];rfl
def proj:Hom C S.quotCpx where
 f n:=(S.sub n).mkQ
 comm _ _:=rfl
def ses:SES S.toCpx C S.quotCpx where
 i:=S.incl
 p:=S.proj
 i_inj _:=Subtype.val_injective
 p_surj n:=Submodule.mkQ_surjective (S.sub n)
 exact n:=by
   ext x
   change (∃ y:S.sub n,y.1=x) ↔ (S.sub n).mkQ x=0
   rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
   exact ⟨fun ⟨y,hy⟩=>hy ▸ y.2,fun hx=>⟨⟨x,hx⟩,rfl⟩⟩
end SubCpx
section FieldLemmas
variable {k : Type} [Field k]
lemma finite_of_exact {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Module.Finite k V] [Module.Finite k U]:Module.Finite k W:=by
 have h1:Module.Finite k (LinearMap.ker g):=by
   rw [← hex];exact Module.Finite.range f
 have h2:Module.Finite k (W ⧸ LinearMap.ker g) :=
   Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
 exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
lemma subsingleton_of_exact {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Subsingleton V] [Subsingleton U]:Subsingleton W:=by
 refine subsingleton_iff.mpr fun x y => ?_
 have hxy:x - y ∈ LinearMap.ker g:=Subsingleton.elim _ _
 rw [← hex] at hxy
 rcases hxy with ⟨v,hv⟩
 rw [Subsingleton.elim v 0,map_zero] at hv
 exact sub_eq_zero.mp hv.symm
lemma _H {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Module.Finite k W] :
   (Module.finrank k W : ℤ) =
     (Module.finrank k (LinearMap.range f) : ℤ)+(Module.finrank k (LinearMap.range g) : ℤ):=by
 have h:=LinearMap.finrank_range_add_finrank_ker g
 rw [← hex] at h
 omega
lemma SES.euler_add {A B C : Cpx k} (S : SES A B C) (N : ℕ)
   (hAf:∀ i,Module.Finite k (A.H i))
   (hCf:∀ i,Module.Finite k (C.H i))
   (_hA0:∀ i,N < i → Subsingleton (A.H i))
   (hC0:∀ i,N < i → Subsingleton (C.H i)) :
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (B.H i) : ℤ)) =
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (A.H i) : ℤ)) +
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)):=by
 have hBf:∀ i,Module.Finite k (B.H i):=fun i =>
   have:=hAf i;have:=hCf i
   finite_of_exact (S.i.mapH i) (S.p.mapH i) (S.exact_B i)
 have hdim_A:∀ i,(Module.finrank k (A.H i) : ℤ) =
     (Module.finrank k (LinearMap.range (S.delta i)) : ℤ) +
     (Module.finrank k (LinearMap.range (S.i.mapH i)) : ℤ):=fun i=>by
   have:=hAf i
   exact _H (S.delta i) (S.i.mapH i) (S.exact_A i)
 have hdim_B:∀ i,(Module.finrank k (B.H i) : ℤ) =
     (Module.finrank k (LinearMap.range (S.i.mapH i)) : ℤ) +
     (Module.finrank k (LinearMap.range (S.p.mapH i)) : ℤ):=fun i=>by
   have:=hBf i
   exact _H (S.i.mapH i) (S.p.mapH i) (S.exact_B i)
 have hdim_C_zero:(Module.finrank k (C.H 0) : ℤ) =
     (Module.finrank k (LinearMap.range (S.p.mapH 0)) : ℤ):=by
   rw [LinearMap.range_eq_top.mpr S.p_mapH_zero_surj,finrank_top]
 have hdim_C_succ:∀ i,(Module.finrank k (C.H (i+1)) : ℤ) =
     (Module.finrank k (LinearMap.range (S.p.mapH (i+1))) : ℤ) +
     (Module.finrank k (LinearMap.range (S.delta i)) : ℤ):=fun i=>by
   have:=hCf (i+1)
   exact _H (S.p.mapH (i+1)) (S.delta i) (S.exact_C i)
 have hδN:Module.finrank k (LinearMap.range (S.delta N))=0:=by
   have:=hC0 (N+1) (by omega)
   have:Subsingleton (LinearMap.range (S.delta N)) :=
     subsingleton_iff.mpr fun a b=>by
       apply Subtype.ext
       rcases a.2 with ⟨y,hy⟩;rcases b.2 with ⟨y',hy'⟩
       rw [← hy,← hy',Subsingleton.elim y y']
   exact Module.finrank_zero_of_subsingleton
 have htel:∀ m,(∑ i ∈ Finset.range (m+1),
     (-1 : ℤ) ^ i * ((Module.finrank k (A.H i) : ℤ) - (Module.finrank k (B.H i) : ℤ) +
       (Module.finrank k (C.H i) : ℤ))) =
     (-1 : ℤ) ^ m * (Module.finrank k (LinearMap.range (S.delta m)) : ℤ):=by
   intro m
   induction m with
   | zero =>
     simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul]
     linarith [hdim_A 0,hdim_B 0,hdim_C_zero]
   | succ m ih =>
     rw [Finset.sum_range_succ,ih]
     have hpow:(-1 : ℤ) ^ (m+1) = -((-1 : ℤ) ^ m):=by ring
     rw [hpow,hdim_A (m+1),hdim_B (m+1),hdim_C_succ m]
     ring
 have hN:=htel N
 rw [hδN,Nat.cast_zero,mul_zero] at hN
 have hsplit:(∑ i ∈ Finset.range (N+1),
     (-1 : ℤ) ^ i * ((Module.finrank k (A.H i) : ℤ) - (Module.finrank k (B.H i) : ℤ) +
       (Module.finrank k (C.H i) : ℤ))) =
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (A.H i) : ℤ)) -
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (B.H i) : ℤ)) +
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)):=by
   simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 linarith
lemma five_lemma
   {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type}
   [AddCommGroup A1] [Module k A1] [AddCommGroup A2] [Module k A2]
   [AddCommGroup A3] [Module k A3] [AddCommGroup A4] [Module k A4]
   [AddCommGroup A5] [Module k A5]
   [AddCommGroup B1] [Module k B1] [AddCommGroup B2] [Module k B2]
   [AddCommGroup B3] [Module k B3] [AddCommGroup B4] [Module k B4]
   [AddCommGroup B5] [Module k B5]
   (a1:A1 →ₗ[k] A2) (a2:A2 →ₗ[k] A3) (a3:A3 →ₗ[k] A4) (a4:A4 →ₗ[k] A5)
   (b1:B1 →ₗ[k] B2) (b2:B2 →ₗ[k] B3) (b3:B3 →ₗ[k] B4) (b4:B4 →ₗ[k] B5)
   (f1:A1 →ₗ[k] B1) (f2:A2 →ₗ[k] B2) (f3:A3 →ₗ[k] B3)
   (f4:A4 →ₗ[k] B4) (f5:A5 →ₗ[k] B5)
   (ha2:LinearMap.range a1=LinearMap.ker a2)
   (ha3:LinearMap.range a2=LinearMap.ker a3)
   (ha4:LinearMap.range a3=LinearMap.ker a4)
   (hb2:LinearMap.range b1=LinearMap.ker b2)
   (hb3:LinearMap.range b2=LinearMap.ker b3)
   (hb4:LinearMap.range b3=LinearMap.ker b4)
   (hsq1:∀ x,f2 (a1 x)=b1 (f1 x))
   (hsq2:∀ x,f3 (a2 x)=b2 (f2 x))
   (hsq3:∀ x,f4 (a3 x)=b3 (f3 x))
   (hsq4:∀ x,f5 (a4 x)=b4 (f4 x))
   (hf1:Function.Surjective f1)
   (hf2:Function.Bijective f2)
   (hf4:Function.Bijective f4)
   (hf5:Function.Injective f5) :
   Function.Bijective f3:=by
 constructor
 · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro x hx
   have h4:f4 (a3 x)=0:=by rw [hsq3,hx,map_zero]
   have ha3x:a3 x=0:=hf4.1 (by simpa using h4)
   have hx':x ∈ LinearMap.range a2:=by rw [ha3];exact ha3x
   rcases hx' with ⟨y,rfl⟩
   have h2:f2 y ∈ LinearMap.ker b2:=by
     change b2 (f2 y)=0;rw [← hsq2];exact hx
   rw [← hb2] at h2
   rcases h2 with ⟨z,hz⟩
   rcases hf1 z with ⟨w,rfl⟩
   have hw:a1 w=y:=hf2.1 (by rw [hsq1];exact hz)
   rw [← hw]
   have:a1 w ∈ LinearMap.ker a2:=by rw [← ha2];exact ⟨w,rfl⟩
   exact this
 · intro y
   have hy4:b3 y ∈ LinearMap.ker b4:=by
     change b4 (b3 y)=0;have:b3 y ∈ LinearMap.range b3:=⟨y,rfl⟩;rw [hb4] at this;exact this
   rcases hf4.2 (b3 y) with ⟨x4,hx4⟩
   have hx4_ker:a4 x4 ∈ LinearMap.ker f5:=by
     change f5 (a4 x4)=0;rw [hsq4,hx4];exact hy4
   have:a4 x4=0:=hf5 (by simpa using hx4_ker)
   have hx4_range:x4 ∈ LinearMap.range a3:=by rw [ha4];exact this
   rcases hx4_range with ⟨x3,rfl⟩
   have hdiff:y - f3 x3 ∈ LinearMap.ker b3:=by
     change b3 (y - f3 x3)=0;rw [map_sub,← hsq3,hx4,sub_self]
   rw [← hb3] at hdiff
   rcases hdiff with ⟨z2,hz2⟩
   rcases hf2.2 z2 with ⟨x2,rfl⟩
   refine ⟨x3+a2 x2,?_⟩
   rw [map_add,hsq2,hz2,add_sub_cancel]
end FieldLemmas
end Cpx
abbrev _cW (p : ℕ):=stdSimplex ℝ (Fin (p+1))
abbrev Sing (p : ℕ) (X:Type) [TopologicalSpace X]:=C(_cW p,X)
noncomputable def _cA {p q : ℕ} (f : Fin (p + 1) → Fin (q + 1)) : C(_cW p, _cW q) :=
 ⟨stdSimplex.map f,stdSimplex.continuous_map f⟩
@[simp]
lemma _bC {p q r : ℕ} (g : Fin (q + 1) → Fin (r + 1)) (f : Fin (p + 1) → Fin (q + 1)) :
   (_cA g).comp (_cA f)=_cA (g ∘ f):=by
 ext s j;exact congr_fun (congr_arg DFunLike.coe (stdSimplex.map_comp_apply f g s)) j
@[simp]
lemma _bW (p : ℕ):_cA (id:Fin (p+1) → Fin (p+1))=ContinuousMap.id _:=by
 ext s j;exact congr_fun (congr_arg DFunLike.coe (stdSimplex.map_id_apply s)) j
noncomputable def _cn (p : ℕ) (i:Fin (p+2)):C(_cW p,_cW (p+1)) :=
 _cA i.succAbove
lemma _bj (p : ℕ) (i:Fin (p+2)) (j:Fin (p+2)) (h:i ≤ j) :
   (_cn (p+1) j.succ).comp (_cn p i) =
   (_cn (p+1) i.castSucc).comp (_cn p j):=by
 dsimp [_cn]
 rw [_bC,_bC]
 congr 1
 funext k
 rw [Function.comp_apply,Function.comp_apply]
 simp only [Fin.succAbove]
 split_ifs with ha hb hc hd he hf hg hh
 all_goals first | rfl | (exfalso;simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.le_def] at *;omega)
def Sing.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
   {p : ℕ} (σ : Sing p X) : Sing p Y := f.comp σ
noncomputable def Sing.face {X : Type} [TopologicalSpace X] {p : ℕ}
   (σ : Sing (p+1) X) (i:Fin (p+2)):Sing p X :=
 σ.comp (_cn p i)
noncomputable def _cU (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ) :
   (Sing (p+1) X →₀ R) →ₗ[R] (Sing p X →₀ R) :=
 Finsupp.linearCombination R fun σ : Sing (p+1) X =>
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (σ.face i) 1
lemma _bF (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ)
   (σ : Sing (p+1) X) :
   _cU R X p (Finsupp.single σ 1) =
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (σ.face i) 1:=by
 simp [_cU]
lemma _aN (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ) :
   (_cU R X p).comp (_cU R X (p+1))=0:=by
 apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
 simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.zero_apply]
 have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul,map_smul]
 suffices h0:_cU R X p (_cU R X (p+1) (Finsupp.single σ 1))=0 by rw [h0,smul_zero]
 rw [_bF,map_sum]
 simp_rw [map_smul,_bF,Finset.smul_sum,smul_smul,← pow_add]
 let S:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.2.castSucc < x.1
 let T:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.1 ≤ x.2.castSucc
 have hpart:(∑ j:Fin (p+3),∑ i:Fin (p+2),
     (-1:R) ^ (j.val+i.val) • Finsupp.single ((σ.face j).face i) (1:R)) =
     (∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R)) +
     (∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R)):=by
   rw [← Fintype.sum_prod_type',← Finset.sum_union]
   · congr 1;ext ⟨j,i⟩;simp only [S,T,Finset.mem_union,Finset.mem_filter,
       Finset.mem_univ,true_and];exact iff_of_true trivial (lt_or_ge i.castSucc j)
   · rw [Finset.disjoint_left];intro ⟨j,i⟩ hS hT
     simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hS hT
     exact not_le_of_gt hS hT
 rw [hpart]
 have hbij:∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R) =
     -∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R):=by
   rw [← Finset.sum_neg_distrib]
   refine Finset.sum_bij (fun x hx=>(x.2.castSucc,x.1.pred (by
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
     intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx))) ?_ ?_ ?_ ?_
   · intro ⟨j,i⟩ hx
     simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
     have hlt:i.val < j.val:=hx
     change i.val ≤ j.val - 1;omega
   · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
     simp only [Prod.mk.injEq] at heq
     exact Prod.ext (by simpa using congrArg Fin.succ heq.2) (Fin.castSucc_injective _ heq.1)
   · intro ⟨j,i⟩ hy
     simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hy
     have hne:j ≠ Fin.last (p+2):=by
       intro h;have hj:j.val=p+2:=congrArg Fin.val h
       have hi:i.val < p+2:=i.isLt
       have:j.val ≤ i.val:=hy;omega
     refine ⟨(i.succ,j.castPred hne),?_,by ext <;> simp⟩
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
     simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.coe_castPred]
     exact Nat.lt_succ_of_le hy
   · intro ⟨j,i⟩ hx
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
     set j':Fin (p+2):=j.pred (by intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx)
     have hjj:j=j'.succ:=(Fin.succ_pred j _).symm
     have hlt:i.val < j.val:=hx
     have hle:i ≤ j':=by
       change i.val ≤ j.val - 1;omega
     have hface:(σ.face j).face i=(σ.face i.castSucc).face j':=by
       dsimp [Sing.face]
       rw [hjj]
       change σ.comp ((_cn (p+1) j'.succ).comp (_cn p i)) =
              σ.comp ((_cn (p+1) i.castSucc).comp (_cn p j'))
       rw [_bj p i j' hle]
     have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.castSucc.val+j'.val)):=by
       have hjv:j.val=j'.val+1:=by rw [hjj];rfl
       rw [hjv,Fin.val_castSucc,show j'.val+1+i.val=(i.val+j'.val)+1 by omega,
         pow_succ,mul_neg_one]
     rw [hface,hsign,neg_smul]
 rw [hbij,neg_add_cancel]
noncomputable abbrev SingCpx (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]:Cpx R where
 obj p:=Sing p X →₀ R
 add _:=inferInstance
 mod _:=inferInstance
 d p:=_cU R X p
 dd p:=_aN R X p
noncomputable def SingCpx.map (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) :
   Cpx.Hom (SingCpx R X) (SingCpx R Y) where
 f p:=Finsupp.lmapDomain R R (Sing.map f)
 comm p x:=by
   have:(Finsupp.lmapDomain R R (Sing.map f)).comp (_cU R X p) =
       (_cU R Y p).comp (Finsupp.lmapDomain R R (Sing.map f)):=by
     apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
     simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single]
     have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     have hsm':Finsupp.single (Sing.map f σ) r=r • Finsupp.single (Sing.map f σ) (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [hsm,hsm',map_smul,_bF,Finsupp.mapDomain_smul,map_smul,_bF,
         Finsupp.mapDomain_finsetSum]
     congr 1
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [Finsupp.mapDomain_smul,Finsupp.mapDomain_single]
     rfl
   exact _lCF this x
@[simp]
lemma SingCpx.map_id (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   SingCpx.map R (ContinuousMap.id X)=Cpx.Hom.id (SingCpx R X):=by
 apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp [SingCpx.map,Sing.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
lemma SingCpx.map_comp (R : Type) [CommRing R] {X Y Z : Type}
   [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
   (g:C(Y,Z)) (f:C(X,Y)) :
   SingCpx.map R (g.comp f)=Cpx.Hom.comp (SingCpx.map R g) (SingCpx.map R f):=by
 apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp [SingCpx.map,Sing.map,Cpx.Hom.comp,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
   ContinuousMap.comp_assoc]
abbrev SingH (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X]:Type :=
 (SingCpx R X).H n
noncomputable def SingH.map (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) :
   SingH R n X →ₗ[R] SingH R n Y :=
 (SingCpx.map R f).mapH n
@[simp]
lemma SingH.map_id (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X] :
   SingH.map R n (ContinuousMap.id X)=LinearMap.id:=by
 change (SingCpx.map R (ContinuousMap.id X)).mapH n=LinearMap.id
 rw [SingCpx.map_id,Cpx.Hom.mapH_id]
lemma SingH.map_comp (R : Type) [CommRing R] (n : ℕ) {X Y Z : Type}
   [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
   (g:C(Y,Z)) (f:C(X,Y)) :
   SingH.map R n (g.comp f)=(SingH.map R n g).comp (SingH.map R n f):=by
 change (SingCpx.map R (g.comp f)).mapH n=_
 rw [SingCpx.map_comp,Cpx.Hom.mapH_comp];rfl
noncomputable def SingH.congr (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (e:X ≃ₜ Y) :
   SingH R n X ≃ₗ[R] SingH R n Y :=
 LinearEquiv.ofLinearMap (SingH.map R n ⟨e,e.continuous⟩)
   (SingH.map R n ⟨e.symm,e.symm.continuous⟩)
   (by rw [← SingH.map_comp];convert SingH.map_id R n Y;ext x;simp)
   (by rw [← SingH.map_comp];convert SingH.map_id R n X;ext x;simp)
def _ch (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ):Submodule R (Sing p X →₀ R) where
 carrier := {c | ∀ σ, c σ ≠ 0 → Set.range σ ⊆ A}
 zero_mem':=by simp
 add_mem' := fun {x y} hx hy σ hσ => by
   by_cases h1:x σ = 0
   · exact hy σ (by simpa [h1] using hσ)
   · exact hx σ h1
 smul_mem':=fun r x hx σ hσ =>
   hx σ fun h0=>hσ (by simp [h0])
@[simp]
lemma _bm (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ) (c:Sing p X →₀ R) :
   c ∈ _ch R A p ↔ ∀ σ,c σ ≠ 0 → Set.range σ ⊆ A:=Iff.rfl
noncomputable def _bI (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X):Cpx.SubCpx (SingCpx R X) where
 sub p:=_ch R A p
 d_mem p {x} hx := by
   classical
   let x':Sing (p+1) X →₀ R:=x
   intro τ hτ
   have hτs : τ ∈ (_cU R X p x').support:=Finsupp.mem_support_iff.mpr hτ
   have hxsum:x'=∑ σ ∈ x'.support,Finsupp.single σ (x' σ):=(Finsupp.sum_single x').symm
   rw [hxsum,map_sum] at hτs
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτs) with ⟨σ,hσ,hτ'⟩
   have hsm:Finsupp.single σ (x' σ)=x' σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF] at hτ'
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hτ')) with ⟨i,_,hi⟩
   have hτeq : τ = σ.face i:=by
     by_contra h
     have:=Finsupp.support_smul hi
     simp [Finsupp.mem_support_iff,h] at this
   subst hτeq
   rintro _ ⟨t,rfl⟩
   exact hx σ (_fMS hσ) ⟨_cn p i t,rfl⟩
def _bR {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
 ⟨Subtype.val,continuous_subtype_val⟩
noncomputable def _bG (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X):Cpx.Hom (SingCpx R A) (_bI R A).toCpx where
 f p :=
   { toFun := fun c => ⟨Finsupp.lmapDomain R R (Sing.map (_bR A)) c, by
       classical
       intro τ hτ
       have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR A)) (c:Sing p A →₀ R)).support :=
         Finsupp.mem_support_iff.mpr hτ
       rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,_,rfl⟩
       rintro _ ⟨t,rfl⟩;exact (σ t).2⟩
     map_add':=fun x y=>Subtype.ext (map_add _ x y)
     map_smul':=fun r x=>Subtype.ext (map_smul _ r x) }
 comm p x:=Subtype.ext ((SingCpx.map R (_bR A)).comm p x)
lemma _Q (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ):Function.Bijective ((_bG R A).f p):=by
 classical
 constructor
 · intro x y h
   have hv:Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) x =
             Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) y :=
     congrArg Subtype.val h
   have hinj:Function.Injective (Sing.map (_bR A) (p:=p)):=by
     intro σ τ hst;ext t;exact congrArg (fun f:Sing p X=>f t) hst
   exact Finsupp.mapDomain_injective hinj hv
 · rintro ⟨c,hc⟩
   let c':Sing p X →₀ R:=c
   have:∃ x:Sing p A →₀ R,
       Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) x=c':=by
     let lift (σ : Sing p X) (hσ : σ ∈ c'.support):Sing p A :=
       ⟨fun t=>⟨σ t,hc σ (_fMS hσ) ⟨t,rfl⟩⟩,
        σ.continuous.subtype_mk _⟩
     refine ⟨∑ σ ∈ c'.support.attach,
       Finsupp.single (lift σ.1 σ.2) (c' σ.1),?_⟩
     rw [map_sum]
     conv_rhs=>rw [← Finsupp.sum_single c']
     change (∑ σ ∈ c'.support.attach,Finsupp.mapDomain (Sing.map (_bR A))
         (Finsupp.single (lift σ.1 σ.2) (c' σ.1))) =
       ∑ σ ∈ c'.support,Finsupp.single σ (c' σ)
     rw [← Finset.sum_attach c'.support (fun σ => Finsupp.single σ (c' σ))]
     refine Finset.sum_congr rfl fun σ _ => ?_
     rw [Finsupp.mapDomain_single];rfl
   rcases this with ⟨x,hx⟩
   exact ⟨x,Subtype.ext hx⟩
noncomputable def RelCpx (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (A:Set X) :
   Cpx R :=
 (_bI R A).quotCpx
abbrev RelH (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X] (A:Set X):Type :=
 (RelCpx R X A).H n
noncomputable def RelCpx.map (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
   (f:C(X,Y)) (hf:Set.MapsTo f A B):Cpx.Hom (RelCpx R X A) (RelCpx R Y B) where
 f p:=Submodule.mapQ _ _ (Finsupp.lmapDomain R R (Sing.map f)) (by
   classical
   intro c hc
   change ∀ τ,(Finsupp.mapDomain (Sing.map f) c) τ ≠ 0 → Set.range τ ⊆ B
   intro τ hτ
   have hτs : τ ∈ (Finsupp.mapDomain (Sing.map f) c).support:=Finsupp.mem_support_iff.mpr hτ
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
   rintro _ ⟨t,rfl⟩
   exact hf (hc σ (_fMS hσ) ⟨t,rfl⟩))
 comm p x:=by
   refine Quotient.inductionOn' x fun c => ?_
   change Submodule.Quotient.mk ((SingCpx.map R f).f p ((SingCpx R X).d p c)) =
          Submodule.Quotient.mk ((SingCpx R Y).d p ((SingCpx.map R f).f (p+1) c))
   rw [(SingCpx.map R f).comm p c]
noncomputable def RelH.map (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
   (f:C(X,Y)) (hf:Set.MapsTo f A B):RelH R n X A →ₗ[R] RelH R n Y B :=
 (RelCpx.map R f hf).mapH n
def _cq (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ):Submodule R (Sing p X →₀ R) where
 carrier := {c | ∀ σ, c σ ≠ 0 → ∃ i : ι, Set.range σ ⊆ 𝒰 i}
 zero_mem':=by simp
 add_mem' := fun {x y} hx hy σ hσ => by
   by_cases h1:x σ = 0
   · exact hy σ (by simpa [h1] using hσ)
   · exact hx σ h1
 smul_mem':=fun r x hx σ hσ =>
   hx σ fun h0=>hσ (by simp [h0])
@[simp]
lemma _bD (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) (c:Sing p X →₀ R) :
   c ∈ _cq R 𝒰 p ↔ ∀ σ,c σ ≠ 0 → ∃ i : ι,Set.range σ ⊆ 𝒰 i:=Iff.rfl
noncomputable def _bQ (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X):Cpx.SubCpx (SingCpx R X) where
 sub p:=_cq R 𝒰 p
 d_mem p {x} hx := by
   classical
   let x':Sing (p+1) X →₀ R:=x
   intro τ hτ
   have hτs : τ ∈ (_cU R X p x').support:=Finsupp.mem_support_iff.mpr hτ
   have hxsum:x'=∑ σ ∈ x'.support,Finsupp.single σ (x' σ):=(Finsupp.sum_single x').symm
   rw [hxsum,map_sum] at hτs
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτs) with ⟨σ,hσ,hτ'⟩
   have hsm:Finsupp.single σ (x' σ)=x' σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF] at hτ'
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hτ')) with ⟨j,_,hj⟩
   have hτeq : τ = σ.face j:=by
     by_contra h
     have:=Finsupp.support_smul hj
     simp [Finsupp.mem_support_iff,h] at this
   subst hτeq
   rcases hx σ (_fMS hσ) with ⟨i,hi⟩
   refine ⟨i,?_⟩
   rintro _ ⟨t,rfl⟩
   exact hi ⟨_cn p j t,rfl⟩
lemma _aI (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (p : ℕ) :
   _cq R (fun b:Bool=>if b then A else B) p =
   _ch R A p ⊔ _ch R B p:=by
 classical
 ext c
 constructor
 · intro hc
   rw [← Finsupp.sum_single c]
   change (∑ σ ∈ c.support,Finsupp.single σ (c σ)) ∈ _ch R A p ⊔ _ch R B p
   refine Submodule.sum_mem _ fun σ hσ => ?_
   rcases hc σ (_fMS hσ) with ⟨b,hb⟩
   cases b with
   | true =>
     exact Submodule.mem_sup_left fun τ hτ => by
       have : τ = σ := by by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
       subst this;exact hb
   | false =>
     exact Submodule.mem_sup_right fun τ hτ => by
       have : τ = σ := by by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
       subst this;exact hb
 · intro hc
   rw [Submodule.mem_sup] at hc
   rcases hc with ⟨a,ha,b,hb,rfl⟩
   intro σ hσ
   by_cases h1:a σ = 0
   · exact ⟨false,hb σ (by simpa [h1] using hσ)⟩
   · exact ⟨true,ha σ h1⟩
lemma _b5 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (p : ℕ) :
   _ch R A p ⊓ _ch R B p=_ch R (A ∩ B) p:=by
 ext c
 simp only [Submodule.mem_inf,_bm,Set.subset_inter_iff]
 exact ⟨fun ⟨ha,hb⟩ σ hσ => ⟨ha σ hσ,hb σ hσ⟩,fun h=>⟨fun σ hσ => (h σ hσ).1,fun σ hσ => (h σ hσ).2⟩⟩
noncomputable def _cB (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R where
 obj p:=_ch R A p × _ch R B p
 d p:=LinearMap.prodMap ((_bI R A).toCpx.d p) ((_bI R B).toCpx.d p)
 dd p:=by
   apply LinearMap.ext;rintro ⟨a,b⟩
   exact Prod.ext (Subtype.ext (_lCF (_aN R X p) a.1))
                  (Subtype.ext (_lCF (_aN R X p) b.1))
noncomputable def _cC (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) :
   Cpx.SES (_bI R (A ∩ B)).toCpx (_cB R A B)
     (_bQ R (fun b:Bool=>if b then A else B)).toCpx where
 i :=
   { f := fun p =>
       { toFun := fun z =>
           (⟨z.1,fun σ hσ _ ha=>(z.2 σ hσ ha).1⟩,
            ⟨z.1,fun σ hσ _ ha=>(z.2 σ hσ ha).2⟩)
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 p :=
   { f := fun p =>
       { toFun := fun x =>
           ⟨x.1.1 - x.2.1,fun σ hσ => by
             by_cases h1:x.1.1 σ = 0
             · exact ⟨false,x.2.2 σ (by simpa [h1] using hσ)⟩
             · exact ⟨true,x.1.2 σ h1⟩⟩
         map_add':=fun x y=>Subtype.ext (by
           change (x.1.1+y.1.1) - (x.2.1+y.2.1)=(x.1.1 - x.2.1)+(y.1.1 - y.2.1);abel)
         map_smul':=fun r x=>Subtype.ext (by
           change (r • x.1.1) - (r • x.2.1)=r • (x.1.1 - x.2.1);rw [smul_sub]) }
     comm:=fun p x=>Subtype.ext (by
       change _cU R X p x.1.1 - _cU R X p x.2.1=_cU R X p (x.1.1 - x.2.1)
       rw [map_sub]) }
 i_inj p z1 z2 h:=Subtype.ext (congrArg (fun x=>x.1.1) h)
 p_surj p c:=by
   have hc:(c.1:Sing p X →₀ R) ∈ _ch R A p ⊔ _ch R B p:=by
     have h2:(c.1:Sing p X →₀ R) ∈ _cq R (fun b:Bool=>if b then A else B) p:=c.2
     rwa [_aI] at h2
   obtain ⟨a,ha,b,hb,hab⟩:=(Submodule.mem_sup (p:=_ch R A p) (p':=_ch R B p)).mp hc
   refine ⟨(⟨a,ha⟩,⟨-b,Submodule.neg_mem _ hb⟩),?_⟩
   exact Subtype.ext (by change a - (-b) = c.1; rw [sub_neg_eq_add]; exact hab)
 exact p:=by
   ext ⟨a,b⟩
   constructor
   · rintro ⟨z,hz⟩
     refine Subtype.ext ?_
     change a.1 - b.1=0
     have h1:(z.1:Sing p X →₀ R)=a.1:=congrArg (fun x=>x.1.1) hz
     have h2:(z.1:Sing p X →₀ R)=b.1:=congrArg (fun x=>x.2.1) hz
     rw [← h1,← h2];exact sub_self _
   · intro hab
     have hab':a.1 - b.1=0:=congrArg Subtype.val hab
     have heq:a.1=b.1:=sub_eq_zero.mp hab'
     refine ⟨⟨a.1,fun σ hσ _ hx=>⟨a.2 σ hσ hx,b.2 σ (by rwa [← heq]) hx⟩⟩,?_⟩
     exact Prod.ext (Subtype.ext rfl) (Subtype.ext heq)
lemma _E (R:Type) [CommRing R] (n : ℕ) (X:Type)
   [TopologicalSpace X] [IsEmpty X]:Subsingleton (SingH R n X):=by
 have hne:IsEmpty (Sing n X) :=
   ⟨fun σ => IsEmpty.false (σ ⟨Pi.single (0:Fin (n+1)) (1 : ℝ),
     ⟨fun i=>by simp [Pi.single_apply];split_ifs <;> norm_num,by simp⟩⟩)⟩
 have hsub:Subsingleton (Sing n X →₀ R) :=
   subsingleton_iff.mpr fun f g=>by ext σ;exact IsEmpty.elim hne σ
 refine subsingleton_iff.mpr fun a b => ?_
 induction a using Cpx.H_ind with | h x hx =>
 induction b using Cpx.H_ind with | h y hy =>
 congr 1;exact hsub.elim x y
noncomputable def aug (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   (Sing 0 X →₀ R) →ₗ[R] R :=
 Finsupp.linearCombination R (fun _:Sing 0 X=>(1:R))
lemma _bS (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   (x:Sing 1 X →₀ R):aug R X (_cU R X 0 x)=0:=by
 have:(aug R X).comp (_cU R X 0)=0:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp [aug,_cU,Fin.sum_univ_two]
 exact _lCF this x
noncomputable def _cZ (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   SingH R 0 X →ₗ[R] R :=
 Submodule.liftQ _ ((aug R X).comp ((SingCpx R X).Z 0).subtype) (by
   rintro ⟨x,hx⟩ hx'
   rcases hx' with ⟨y,rfl⟩
   exact _bS R X y)
@[simp]
lemma _ci (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   (x:Sing 0 X →₀ R) (hx:x ∈ (SingCpx R X).Z 0) :
   _cZ R X ((SingCpx R X).mkH 0 x hx)=aug R X x:=rfl
lemma _bw (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) (c:SingH R 0 X) :
   _cZ R Y (SingH.map R 0 f c)=_cZ R X c:=by
 induction c using Cpx.H_ind with | h x hx =>
 change aug R Y (Finsupp.lmapDomain R R (Sing.map f) x)=aug R X x
 have:(aug R Y).comp (Finsupp.lmapDomain R R (Sing.map f))=aug R X:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp [aug,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
 exact _lCF this x
noncomputable def _b6 (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   [PathConnectedSpace X]:SingH R 0 X ≃ₗ[R] R:=by
 let x₀ : X:=Classical.arbitrary X
 let σ₀ : Sing 0 X:=ContinuousMap.const _ x₀
 have hbij:Function.Bijective (_cZ R X):=by
   constructor
   · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
     intro c hc
     induction c using Cpx.H_ind with | h x hx =>
     rw [LinearMap.mem_ker] at hc
     change aug R X x=0 at hc
     rw [Cpx.mkH_eq_zero_iff]
     have hconn:∀ σ : Sing 0 X,
         Finsupp.single σ (1:R) - Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0:=by
       intro σ
       let e0:_cW 0:=⟨fun _=>1,by simp [stdSimplex]⟩
       obtain ⟨γ⟩:=PathConnectedSpace.joined x₀ (σ e0)
       let τ : Sing 1 X :=
         γ.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,stdSimplexHomeomorphUnitInterval.continuous⟩
       refine ⟨Finsupp.single τ 1,?_⟩
       change _cU R X 0 (Finsupp.single τ 1)=_
       rw [_bF,Fin.sum_univ_two]
       simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul]
       have hf0 : τ.face 0 = σ := by
         ext s
         have hs:s=e0:=by
           ext i;fin_cases i
           have:=s.2.2;simp [e0] at this ⊢
         subst hs
         change γ (stdSimplexHomeomorphUnitInterval (_cn 0 0 e0)) = σ e0
         have:stdSimplexHomeomorphUnitInterval (_cn 0 0 e0)=1:=by
           apply Subtype.ext;change (_cn 0 0 e0) 1=1
           simp [_cn,_cA,stdSimplex.map_coe,e0,FunOnFinite.linearMap_apply_apply]
           have : ({x ∈ ({0} : Finset (Fin 1)) | x.succ = 1} : Finset (Fin 1)) = {0} := by decide
           rw [this];simp
         rw [this,γ.target]
       have hf1 : τ.face 1 = σ₀ := by
         ext s
         change γ (stdSimplexHomeomorphUnitInterval (_cn 0 1 s))=x₀
         have:stdSimplexHomeomorphUnitInterval (_cn 0 1 s)=0:=by
           apply Subtype.ext;change (_cn 0 1 s) 1=0
           simp [_cn,_cA,stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
         rw [this,γ.source]
       rw [hf0,hf1,← sub_eq_add_neg]
     let x':Sing 0 X →₀ R:=x
     have hsub:x' - aug R X x' • Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0:=by
       have hxsum:x'=∑ σ ∈ x'.support,x' σ • Finsupp.single σ (1:R):=by
         conv_lhs=>rw [← Finsupp.sum_single x']
         change (∑ σ ∈ x'.support,Finsupp.single σ (x' σ))=_
         refine Finset.sum_congr rfl fun σ _=>by
           rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       have haug:aug R X x'=∑ σ ∈ x'.support,x' σ := by
         conv_lhs=>rw [hxsum,map_sum]
         refine Finset.sum_congr rfl fun σ _=>by simp [aug]
       change x' - aug R X x' • Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0
       have heq_sub:x' - aug R X x' • Finsupp.single σ₀ (1:R) =
           ∑ σ ∈ x'.support,x' σ • (Finsupp.single σ (1:R) - Finsupp.single σ₀ (1:R)):=by
         rw [haug,Finset.sum_smul]
         calc x' - ∑ σ ∈ x'.support,x' σ • Finsupp.single σ₀ (1:R)
             = (∑ σ ∈ x'.support,x' σ • Finsupp.single σ (1:R)) -
               ∑ σ ∈ x'.support,x' σ • Finsupp.single σ₀ (1:R):=congrArg (· - _) hxsum
           _=∑ σ ∈ x'.support,(x' σ • Finsupp.single σ (1:R) -
                 x' σ • Finsupp.single σ₀ (1:R)):=(Finset.sum_sub_distrib _ _).symm
           _=_:=Finset.sum_congr rfl fun σ _=>(smul_sub _ _ _).symm
       rw [heq_sub]
       exact Submodule.sum_mem _ fun σ _=>Submodule.smul_mem _ _ (hconn σ)
     have hc':aug R X x'=0:=hc
     rwa [hc',zero_smul,sub_zero] at hsub
   · intro r
     exact ⟨(SingCpx R X).mkH 0 (r • Finsupp.single σ₀ 1) trivial,by
       change aug R X (r • Finsupp.single σ₀ 1)=r
       simp [aug]⟩
 exact LinearEquiv.ofBijective (_cZ R X) hbij
private lemma _bB {R α M : Type} [CommRing R] [AddCommGroup M] [Module R M]
   {f g : (α →₀ R) →ₗ[R] M} (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
 Finsupp.lhom_ext' fun a=>LinearMap.ext_ring (h a)
def _cb (p : ℕ) (j:Fin (p+1)) (k:Fin (p+2)):Fin (p+1) :=
 if h:k.val ≤ j.val then ⟨k.val,Nat.lt_succ_of_le (le_trans h (Nat.le_of_lt_succ j.isLt))⟩
 else ⟨k.val - 1,by omega⟩
noncomputable def _cd (p : ℕ) (j:Fin (p+1)):C(_cW (p+1),unitInterval) where
 toFun t:=⟨∑ k:Fin (p+2),if j.val < k.val then t k else 0,by
   constructor
   · exact Finset.sum_nonneg fun k _=>by split_ifs;exact t.2.1 k;exact le_rfl
   · calc ∑ k:Fin (p+2),(if j.val < k.val then t k else 0)
         ≤ ∑ k:Fin (p+2),t k:=Finset.sum_le_sum fun k _=>by
           split_ifs;exact le_rfl;exact t.2.1 k
       _=1:=t.2.2⟩
 continuous_toFun:=Continuous.subtype_mk (continuous_finsetSum _ fun k _=>by
   split_ifs
   · exact (continuous_apply k).comp continuous_subtype_val
   · exact continuous_const) _
noncomputable def _cc (p : ℕ) (j:Fin (p+1)):C(_cW (p+1),unitInterval × _cW p) :=
 (_cd p j).prodMk (_cA (_cb p j))
lemma _P {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
   (P:Fin (b+1) → Prop) [DecidablePred P] (t:_cW a) :
   (∑ k:Fin (b+1),if P k then (stdSimplex.map f t) k else 0) =
   ∑ m:Fin (a+1),if P (f m) then t m else 0:=by
 have hcoord:∀ k:Fin (b+1),(stdSimplex.map f t) k =
     ∑ m:Fin (a+1),if f m=k then t m else 0:=by
   intro k
   change (FunOnFinite.linearMap ℝ ℝ f) t k=_
   simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
 simp_rw [hcoord]
 trans ∑ m:Fin (a+1),∑ k:Fin (b+1),if P k then (if f m=k then t m else 0) else 0
 · trans ∑ k:Fin (b+1),∑ m:Fin (a+1),if P k then (if f m=k then t m else 0) else 0
   · refine Finset.sum_congr rfl fun k _=>by split_ifs <;> simp
   · exact Finset.sum_comm
 · refine Finset.sum_congr rfl fun m _=>by
     trans ∑ k:Fin (b+1),if f m=k then (if P k then t m else 0) else 0
     · refine Finset.sum_congr rfl fun k _=>by split_ifs <;> rfl
     · simp [Finset.sum_ite_eq]
lemma _i {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:i.val < j.val) :
   _cb (p+1) j ∘ i.succAbove =
   (⟨i.val,by omega⟩:Fin (p+2)).succAbove ∘ _cb p (⟨j.val - 1,by omega⟩:Fin (p+1)):=by
 funext k;apply Fin.ext
 have hv1:(i.succAbove k).val=if k.val < i.val then k.val else k.val+1:=by
   dsimp [Fin.succAbove];by_cases hk:k.castSucc < i
   · have:k.val < i.val:=hk;simp [hk,this]
   · have:¬ k.val < i.val:=hk;simp [hk,this]
 have hv2:∀ m:Fin (p+1),
     ((⟨i.val,by omega⟩:Fin (p+2)).succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   intro m;dsimp [Fin.succAbove];by_cases hm:m.castSucc < ⟨i.val,by omega⟩
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 dsimp [Function.comp_apply,_cb]
 rw [hv2]
 by_cases h1:(i.succAbove k).val ≤ j.val <;> by_cases h2:k.val ≤ j.val - 1
 · simp only [h2,↓reduceDIte,hv1]
   split_ifs <;> dsimp only <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · simp only [h2,↓reduceDIte,hv1]
   by_cases hki:k.val < i.val
   · rw [hv1,if_pos hki] at h1;exfalso;omega
   · rw [hv1,if_neg hki] at h1
     simp only [hki,↓reduceIte,show ¬ k.val+1 ≤ j.val by omega,↓reduceDIte,
       show ¬ k.val - 1 < i.val by omega];omega
lemma _h {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:j.val+1 < i.val) :
   _cb (p+1) j ∘ i.succAbove =
   (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove ∘ _cb p (⟨j.val,by omega⟩:Fin (p+1)):=by
 funext k;apply Fin.ext
 have hv1:(i.succAbove k).val=if k.val < i.val then k.val else k.val+1:=by
   dsimp [Fin.succAbove];by_cases hk:k.castSucc < i
   · have:k.val < i.val:=hk;simp [hk,this]
   · have:¬ k.val < i.val:=hk;simp [hk,this]
 have hv2:∀ m:Fin (p+1),
     ((⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove m).val=if m.val < i.val - 1 then m.val else m.val+1:=by
   intro m;dsimp [Fin.succAbove];by_cases hm:m.castSucc < ⟨i.val - 1,by omega⟩
   · have:m.val < i.val - 1:=hm;simp [hm,this]
   · have:¬ m.val < i.val - 1:=hm;simp [hm,this]
 dsimp [Function.comp_apply,_cb]
 rw [hv2]
 by_cases h1:(i.succAbove k).val ≤ j.val <;> by_cases h2:k.val ≤ j.val
 · simp only [h1,h2,↓reduceDIte];rw [hv1];split_ifs <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · simp only [h1,h2,↓reduceDIte];rw [hv1];split_ifs <;> omega
lemma _x {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:i.val < j.val) :
   (_cd (p+1) j).comp (_cn (p+1) i) =
   _cd p (⟨j.val - 1,by omega⟩:Fin (p+1)):=by
 ext t
 change (∑ k:Fin (p+3),if j.val < k.val then (stdSimplex.map i.succAbove t) k else 0) =
        (∑ m:Fin (p+2),if j.val - 1 < m.val then t m else 0)
 rw [_P]
 refine Finset.sum_congr rfl fun m _ => ?_
 have hv:(i.succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   dsimp [Fin.succAbove];by_cases hm:m.castSucc < i
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 have:(j.val < (i.succAbove m).val) ↔ (j.val - 1 < m.val):=by rw [hv];split_ifs <;> omega
 simp [this]
lemma _w {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:j.val+1 < i.val) :
   (_cd (p+1) j).comp (_cn (p+1) i) =
   _cd p (⟨j.val,by omega⟩:Fin (p+1)):=by
 ext t
 change (∑ k:Fin (p+3),if j.val < k.val then (stdSimplex.map i.succAbove t) k else 0) =
        (∑ m:Fin (p+2),if j.val < m.val then t m else 0)
 rw [_P]
 refine Finset.sum_congr rfl fun m _ => ?_
 have hv:(i.succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   dsimp [Fin.succAbove];by_cases hm:m.castSucc < i
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 have:(j.val < (i.succAbove m).val) ↔ (j.val < m.val):=by rw [hv];split_ifs <;> omega
 simp [this]
lemma _aa {p : ℕ} :
   (_cc p 0).comp (_cn p 0) =
   (ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id _):=by
 ext t k
 · change (∑ r:Fin (p+2),if 0 < r.val then (stdSimplex.map (0:Fin (p+2)).succAbove t) r else 0)=1
   rw [_P]
   have h1:∀ m:Fin (p+1),0 < ((0:Fin (p+2)).succAbove m).val:=fun m=>by
     simp
   simp_rw [if_pos (h1 _)]
   exact t.2.2
 · change ((_cA (_cb p 0)).comp (_cA (0:Fin (p+2)).succAbove) t) k=t k
   rw [_bC]
   have hid:_cb p 0 ∘ (0:Fin (p+2)).succAbove=id:=by
     funext m;ext;simp [_cb]
   rw [hid,_bW];rfl
lemma _9 {p : ℕ} :
   (_cc p (Fin.last p)).comp (_cn p (Fin.last (p+1))) =
   (ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id _):=by
 ext t k
 · change (∑ r:Fin (p+2),if p < r.val then (stdSimplex.map (Fin.last (p+1)).succAbove t) r else 0)=0
   rw [_P]
   refine Finset.sum_eq_zero fun m _ => ?_
   have hm:¬ p < ((Fin.last (p+1)).succAbove m).val:=by simp [Fin.succAbove_last];omega
   exact if_neg hm
 · change ((_cA (_cb p (Fin.last p))).comp (_cA (Fin.last (p+1)).succAbove) t) k=t k
   rw [_bC]
   have hid:_cb p (Fin.last p) ∘ (Fin.last (p+1)).succAbove=id:=by
     funext m;ext;simp [_cb,Fin.succAbove_last,Nat.le_of_lt_succ m.isLt]
   rw [hid,_bW];rfl
lemma _al {p : ℕ} (j : Fin p) :
   (_cc p j.castSucc).comp (_cn p j.succ.castSucc) =
   (_cc p j.succ).comp (_cn p j.succ.castSucc):=by
 ext t k
 · change (∑ r:Fin (p+2),if j.val < r.val then (stdSimplex.map j.succ.castSucc.succAbove t) r else 0) =
          (∑ r:Fin (p+2),if j.val+1 < r.val then (stdSimplex.map j.succ.castSucc.succAbove t) r else 0)
   rw [_P,_P]
   refine Finset.sum_congr rfl fun m _ => ?_
   have hne:(j.succ.castSucc.succAbove m).val ≠ j.val+1 :=
     fun h=>Fin.succAbove_ne j.succ.castSucc m (Fin.ext h)
   have hiff:(j.val < (j.succ.castSucc.succAbove m).val) ↔ (j.val+1 < (j.succ.castSucc.succAbove m).val):=by omega
   by_cases hc:j.val < (j.succ.castSucc.succAbove m).val
   · rw [if_pos hc,if_pos (hiff.mp hc)]
   · rw [if_neg hc,if_neg (mt hiff.mpr hc)]
 · change ((_cA (_cb p j.castSucc)).comp (_cA j.succ.castSucc.succAbove) t) k =
          ((_cA (_cb p j.succ)).comp (_cA j.succ.castSucc.succAbove) t) k
   rw [_bC,_bC]
   have hfun:_cb p j.castSucc ∘ j.succ.castSucc.succAbove =
       _cb p j.succ ∘ j.succ.castSucc.succAbove:=by
     funext m;apply Fin.ext
     dsimp [_cb]
     have hne:(j.succ.castSucc.succAbove m).val ≠ j.val+1 :=
       fun h=>Fin.succAbove_ne j.succ.castSucc m (Fin.ext h)
     split_ifs <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
   rw [hfun]
noncomputable def _bn (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (H:C(unitInterval × X,Y)) :
   Cpx.Homotopy
     (SingCpx.map R (H.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id X))))
     (SingCpx.map R (H.comp ((ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id X)))) where
 s p:=Finsupp.linearCombination R fun σ : Sing p X =>
   ∑ j:Fin (p+1),(-1:R) ^ j.val •
     Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc p j))) 1
 zero x:=by
   have:((SingCpx R Y).d 0).comp (Finsupp.linearCombination R fun σ : Sing 0 X =>
     ∑ j:Fin 1,(-1:R) ^ j.val •
       Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 j))) 1) =
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f 0 -
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f 0:=by
     apply _bB;intro σ
     have h0:Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 0))) 0 =
         Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ := by
       dsimp [Sing.face,Sing.map]
       have hp:=_aa (p:=0)
       ext t;exact congrArg H (congrArg (fun f=>((ContinuousMap.id unitInterval).prodMap σ) (f t)) hp)
     have h1:Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 0))) 1 =
         Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ := by
       dsimp [Sing.face,Sing.map]
       have hp:=_9 (p:=0)
       ext t;exact congrArg H (congrArg (fun f=>((ContinuousMap.id unitInterval).prodMap σ) (f t)) hp)
     change _cU R Y 0 (Finsupp.linearCombination R _ (Finsupp.single σ 1)) =
       (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f 0 (Finsupp.single σ 1) -
       (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f 0 (Finsupp.single σ 1)
     rw [Finsupp.linearCombination_single,one_smul,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,
       _bF,Fin.sum_univ_two,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,
       h0,h1,← sub_eq_add_neg]
     simp only [one_smul,SingCpx.map,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
   exact _lCF this x
 succ p x:=by
   let P (q : ℕ):(Sing q X →₀ R) →ₗ[R] (Sing (q+1) Y →₀ R) :=
     Finsupp.linearCombination R fun σ : Sing q X =>
       ∑ j:Fin (q+1),(-1:R) ^ j.val •
         Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc q j))) 1
   have hmain:(_cU R Y (p+1)).comp (P (p+1))+(P p).comp (_cU R X p) =
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f (p+1) -
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f (p+1):=by
     apply _bB;intro σ
     let f (j:Fin (p+2)) (i:Fin (p+3)):Sing (p+1) Y :=
       Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc (p+1) j))) i
     let g (i:Fin (p+2)) (j:Fin (p+1)):Sing (p+1) Y :=
       H.comp (((ContinuousMap.id unitInterval).prodMap (σ.face i)).comp (_cc p j))
     let A1:=∑ j:Fin (p+2),∑ i:Fin (p+3),
       (-1:R) ^ (j.val+i.val) • Finsupp.single (f j i) (1:R)
     let A2:=∑ i:Fin (p+2),∑ j:Fin (p+1),
       (-1:R) ^ (i.val+j.val) • Finsupp.single (g i j) (1:R)
     have hA1:(∑ j:Fin (p+2),(-1:R) ^ j.val •
         ∑ i:Fin (p+3),(-1:R) ^ i.val • Finsupp.single (f j i) (1:R))=A1:=by
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => ?_;rw [smul_smul,pow_add]
     have hA2:(∑ i:Fin (p+2),(-1:R) ^ i.val •
         ∑ j:Fin (p+1),(-1:R) ^ j.val • Finsupp.single (g i j) (1:R))=A2:=by
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun j _ => ?_;rw [smul_smul,pow_add]
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       P,Finsupp.linearCombination_single,one_smul,map_sum,map_smul,
       _bF,SingCpx.map,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     change (∑ j:Fin (p+2),(-1:R) ^ j.val •
         ∑ i:Fin (p+3),(-1:R) ^ i.val • Finsupp.single (f j i) (1:R)) +
       (∑ i:Fin (p+2),(-1:R) ^ i.val •
         ∑ j:Fin (p+1),(-1:R) ^ j.val • Finsupp.single (g i j) (1:R))=_
     rw [hA1,hA2]
     let S_lt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+3)=>x.2.val < x.1.val
     let S_gt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+3)=>x.1.val+1 < x.2.val
     let T_lt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+1)=>x.1.val ≤ x.2.val
     let T_gt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+1)=>x.2.val < x.1.val
     let term1 (x:Fin (p+2) × Fin (p+3)) :=
       (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (f x.1 x.2) (1:R)
     let term2 (x:Fin (p+2) × Fin (p+1)) :=
       (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (g x.1 x.2) (1:R)
     have hA1_split:A1=(∑ j:Fin (p+2),term1 (j,j.castSucc)) +
         (∑ j:Fin (p+2),term1 (j,j.succ)) +
         (∑ x ∈ S_lt,term1 x)+(∑ x ∈ S_gt,term1 x):=by
       dsimp only [A1];rw [← Fintype.sum_prod_type']
       let D1:=Finset.univ.image fun j:Fin (p+2)=>(j,j.castSucc)
       let D2:=Finset.univ.image fun j:Fin (p+2)=>(j,j.succ)
       have hD1:∑ x ∈ D1,term1 x=∑ j:Fin (p+2),term1 (j,j.castSucc) :=
         Finset.sum_image fun _ _ _ _ h=>(Prod.mk.inj h).1
       have hD2:∑ x ∈ D2,term1 x=∑ j:Fin (p+2),term1 (j,j.succ) :=
         Finset.sum_image fun _ _ _ _ h=>(Prod.mk.inj h).1
       rw [← hD1,← hD2,← Finset.sum_union,← Finset.sum_union,← Finset.sum_union]
       · congr 1;ext ⟨j,i⟩
         simp only [Finset.mem_union,D1,D2,S_lt,S_gt,Finset.mem_image,Finset.mem_univ,
           Finset.mem_filter,true_and,Prod.mk.injEq]
         constructor
         · intro _
           by_cases h1:i.val < j.val
           · exact Or.inl (Or.inr h1)
           · by_cases h2:i.val=j.val
             · exact Or.inl (Or.inl (Or.inl ⟨j,rfl,Fin.ext h2.symm⟩))
             · by_cases h3:i.val=j.val+1
               · exact Or.inl (Or.inl (Or.inr ⟨j,rfl,Fin.ext h3.symm⟩))
               · exact Or.inr (by omega)
         · intro _;trivial
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [Finset.mem_union,D1,D2,S_lt,S_gt,Finset.mem_image,Finset.mem_filter,
           Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) | hlt <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [Finset.mem_union,D1,D2,S_lt,Finset.mem_image,Finset.mem_filter,
           Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [D1,D2,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with ⟨j1,rfl,rfl⟩;rcases h2 with ⟨j2,rfl,he⟩
         have:=congrArg Fin.val he;simp [Fin.val_castSucc,Fin.val_succ] at this
     have hA2_split:A2=(∑ x ∈ T_lt,term2 x)+(∑ x ∈ T_gt,term2 x):=by
       dsimp only [A2];rw [← Fintype.sum_prod_type',← Finset.sum_union]
       · congr 1;ext ⟨i,j⟩
         simp only [T_lt,T_gt,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
         exact ⟨fun _=>le_or_gt i.val j.val,fun _=>trivial⟩
       · rw [Finset.disjoint_left];intro ⟨i,j⟩ h1 h2
         simp only [T_lt,T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         omega
     have hcanc_lt:∑ x ∈ S_lt,term1 x = -∑ x ∈ T_lt,term2 x:=by
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_bij (fun x hx =>
         (⟨x.2.val,by simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;have:=x.1.isLt;omega⟩,
          ⟨x.1.val - 1,by simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;have:=x.1.isLt;omega⟩))
         ?_ ?_ ?_ ?_
       · intro ⟨j,i⟩ hx
         simp only [S_lt,T_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
         change i.val ≤ j.val - 1;have:=j.isLt;omega
       · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
         simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         simp only [Prod.mk.injEq,Fin.mk.injEq] at heq
         have h2:j1.val - 1=j2.val - 1:=heq.2
         have hj1:j1.val=(j1.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         have hj2:j2.val=(j2.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         exact Prod.ext (Fin.ext (by rw [hj1,hj2,h2])) (Fin.ext heq.1)
       · intro ⟨i,j⟩ hy
         simp only [T_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hy
         refine ⟨(j.succ,i.castSucc),?_,?_⟩
         · simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Fin.val_succ];omega
         · ext <;> simp
       · intro ⟨j,i⟩ hx
         simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx
         dsimp only [term1,term2]
         have hfg:f j i=g ⟨i.val,by omega⟩ ⟨j.val - 1,by omega⟩:=by
           dsimp [f,g,Sing.face]
           ext t;apply congrArg H;apply Prod.ext
           · exact congrArg (fun φ => φ t) (_x j i hx)
           · apply congrArg σ
             have hp:=_i j i hx
             change (_cA (_cb (p+1) j)) (_cA i.succAbove t) =
                    (_cA (⟨i.val,by omega⟩:Fin (p+2)).succAbove) (_cA (_cb p ⟨j.val - 1,by omega⟩) t)
             rw [show _cA (_cb (p+1) j) (_cA i.succAbove t) =
               _cA (_cb (p+1) j ∘ i.succAbove) t from by rw [← _bC];rfl,
               show _cA (⟨i.val,by omega⟩:Fin (p+2)).succAbove (_cA (_cb p ⟨j.val - 1,by omega⟩) t) =
               _cA ((⟨i.val,by omega⟩:Fin (p+2)).succAbove ∘ _cb p ⟨j.val - 1,by omega⟩) t from by
                 rw [← _bC];rfl,hp]
         have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.val+(j.val - 1))):=by
           have:j.val+i.val=(i.val+(j.val - 1))+1:=by omega
           rw [this,pow_succ,mul_neg_one]
         rw [hfg,hsign,neg_smul]
     have hcanc_gt:∑ x ∈ S_gt,term1 x = -∑ x ∈ T_gt,term2 x:=by
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_bij (fun x hx =>
         (⟨x.2.val - 1,by simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;omega⟩,
          ⟨x.1.val,by simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;omega⟩))
         ?_ ?_ ?_ ?_
       · intro ⟨j,i⟩ hx
         simp only [S_gt,T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
         change j.val < i.val - 1;omega
       · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
         simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         simp only [Prod.mk.injEq,Fin.mk.injEq] at heq
         have h1:i1.val - 1=i2.val - 1:=heq.1
         have hi1:i1.val=(i1.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         have hi2:i2.val=(i2.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         exact Prod.ext (Fin.ext heq.2) (Fin.ext (by rw [hi1,hi2,h1]))
       · intro ⟨i,j⟩ hy
         simp only [T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hy
         refine ⟨(j.castSucc,i.succ),?_,?_⟩
         · simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Fin.val_succ];omega
         · ext <;> simp
       · intro ⟨j,i⟩ hx
         simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx
         dsimp only [term1,term2]
         have hfg:f j i=g ⟨i.val - 1,by omega⟩ ⟨j.val,by omega⟩:=by
           dsimp [f,g,Sing.face]
           ext t;apply congrArg H;apply Prod.ext
           · exact congrArg (fun φ => φ t) (_w j i hx)
           · apply congrArg σ
             have hp:=_h j i hx
             change (_cA (_cb (p+1) j)) (_cA i.succAbove t) =
                    (_cA (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove) (_cA (_cb p ⟨j.val,by omega⟩) t)
             rw [show _cA (_cb (p+1) j) (_cA i.succAbove t) =
               _cA (_cb (p+1) j ∘ i.succAbove) t from by rw [← _bC];rfl,
               show _cA (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove (_cA (_cb p ⟨j.val,by omega⟩) t) =
               _cA ((⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove ∘ _cb p ⟨j.val,by omega⟩) t from by
                 rw [← _bC];rfl,hp]
         have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.val - 1+j.val)):=by
           have:j.val+i.val=(i.val - 1+j.val)+1:=by omega
           rw [this,pow_succ,mul_neg_one]
         rw [hfg,hsign,neg_smul]
     have hdiag:(∑ j:Fin (p+2),term1 (j,j.castSucc)) +
         (∑ j:Fin (p+2),term1 (j,j.succ)) =
         Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) -
         Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R):=by
       have ht1:∀ j:Fin (p+2),term1 (j,j.castSucc)=Finsupp.single (f j j.castSucc) (1:R):=fun j=>by
         change (-1:R) ^ (j.val+j.val) • _=_
         rw [← two_mul,pow_mul,neg_one_sq,one_pow,one_smul]
       have ht2:∀ j:Fin (p+2),term1 (j,j.succ) = -Finsupp.single (f j j.succ) (1:R):=fun j=>by
         change (-1:R) ^ (j.val+(j.val+1)) • _=_
         rw [show j.val+(j.val+1)=2 * j.val+1 by omega,
           pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_smul]
       simp_rw [ht1,ht2]
       rw [Fin.sum_univ_succ (fun j=>Finsupp.single (f j j.castSucc) (1:R)),
           Fin.sum_univ_castSucc (fun j => -Finsupp.single (f j j.succ) (1:R))]
       have hmid:(∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
           (∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R))=0:=by
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_eq_zero fun j _ => ?_
         have heq:f j.succ j.succ.castSucc=f j.castSucc j.castSucc.succ:=by
           dsimp [f,Sing.face];ext t
           have hm:=congrArg (fun φ => φ t) (_al j)
           exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hm.symm)
         rw [heq,add_neg_cancel]
       have hf0:f 0 (0:Fin (p+2)).castSucc =
           Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ := by
         dsimp [f,Sing.face,Sing.map];ext t
         have hp:=congrArg (fun φ => φ t) (_aa (p:=p+1))
         exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hp)
       have hfl:f (Fin.last (p+1)) (Fin.last (p+1)).succ =
           Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ := by
         dsimp [f,Sing.face,Sing.map];ext t
         have hp:=congrArg (fun φ => φ t) (_9 (p:=p+1))
         exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hp)
       rw [hf0,hfl]
       rw [show (Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) +
             ∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
             ((∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R)) +
              -Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R)) =
           Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) +
             ((∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
              (∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R))) +
             -Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R) by abel,
           hmid,add_zero,sub_eq_add_neg]
     rw [hA1_split,hA2_split,hcanc_lt,hcanc_gt]
     calc (∑ j:Fin (p+2),term1 (j,j.castSucc))+(∑ j:Fin (p+2),term1 (j,j.succ)) +
           -∑ x ∈ T_lt,term2 x + -∑ x ∈ T_gt,term2 x +
           ((∑ x ∈ T_lt,term2 x)+(∑ x ∈ T_gt,term2 x))
         = (∑ j:Fin (p+2),term1 (j,j.castSucc))+(∑ j:Fin (p+2),term1 (j,j.succ)):=by abel
       _=_:=hdiag
   exact _lCF hmain x
lemma SingH.map_eq_of_homotopic (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) :
   SingH.map R n f=SingH.map R n g:=by
 obtain ⟨H⟩:=h
 have ht:=_bn R H.toContinuousMap
 have h1:H.toContinuousMap.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id X))=g:=by
   ext x;exact H.apply_one x
 have h0:H.toContinuousMap.comp ((ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id X))=f:=by
   ext x;exact H.apply_zero x
 have heq:=ht.mapH_eq n
 rw [h1,h0] at heq
 exact heq.symm
noncomputable def SingH.ofHomotopyEquiv (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (e:ContinuousMap.HomotopyEquiv X Y) :
   SingH R n X ≃ₗ[R] SingH R n Y :=
 LinearEquiv.ofLinear (SingH.map R n e.toFun) (SingH.map R n e.invFun)
   (by rw [← SingH.map_comp,SingH.map_eq_of_homotopic R n e.right_inv,SingH.map_id])
   (by rw [← SingH.map_comp,SingH.map_eq_of_homotopic R n e.left_inv,SingH.map_id])
lemma _b (R:Type) [CommRing R] (n : ℕ) (X:Type)
   [TopologicalSpace X] [ContractibleSpace X] (hn:0 < n) :
   Subsingleton (SingH R n X):=by
 let e:SingH R n X ≃ₗ[R] SingH R n PUnit :=
   SingH.ofHomotopyEquiv R n (Classical.choice (ContractibleSpace.hequiv_unit X))
 refine e.toEquiv.subsingleton_congr.mpr ?_
 let σ (m : ℕ):Sing m PUnit:=ContinuousMap.const _ PUnit.unit
 have huniq:∀ m (τ : Sing m PUnit),τ = σ m:=fun _ _=>by ext
 have:∀ k,(SingCpx R PUnit).Z (k+1) ≤ (SingCpx R PUnit).B (k+1):=by
   intro k c hc
   have hd:∀ m (r:R),_cU R PUnit m (Finsupp.single (σ (m+1)) r) =
       (∑ i:Fin (m+2),(-1:R) ^ i.val) • Finsupp.single (σ m) r:=by
     intro m r
     have hsm:Finsupp.single (σ (m+1)) r=r • Finsupp.single (σ (m+1)) (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [hsm,map_smul,_bF,Finset.smul_sum]
     have hface:∀ i:Fin (m+2),(σ (m+1)).face i = σ m:=fun _=>by ext
     have hface_smul:∀ i:Fin (m+2),r • (-1:R) ^ i.val • Finsupp.single ((σ (m+1)).face i) (1:R)=(-1:R) ^ i.val • Finsupp.single (σ m) r:=fun i=>by rw [hface i,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [Finset.sum_congr rfl fun i _=>hface_smul i,← Finset.sum_smul]
   have hc_eq:(c:Sing (k+1) PUnit →₀ R)=Finsupp.single (σ (k+1)) (c (σ (k+1))):=by
     change (c:Sing (k+1) PUnit →₀ R)=_
     ext τ;rw [huniq (k+1) τ];simp
   have hsum_even:∀ m : ℕ,∑ i:Fin (2 * m+3),(-1:R) ^ i.val=1:=by
     intro m;induction m with
     | zero=>simp [Fin.sum_univ_three]
     | succ m ih =>
       rw [show 2 * (m+1)+3=(2 * m+3)+2 by omega,Fin.sum_univ_castSucc,
         Fin.sum_univ_castSucc]
       have hsum_eq:(∑ i:Fin (2 * m+3),(-1:R) ^ i.castSucc.castSucc.val)=1:=ih
       have h1:(-1:R) ^ (Fin.last (2 * m+3)).castSucc.val = -1:=by
         change (-1:R) ^ (2 * m+3) = -1
         rw [show 2 * m+3=2 * (m+1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
       have h2:(-1:R) ^ (Fin.last (2 * m+4)).val=1:=by
         change (-1:R) ^ (2 * m+4)=1
         rw [show 2 * m+4=2 * (m+2) by omega,pow_mul,neg_one_sq,one_pow]
       rw [hsum_eq,h1,h2];ring
   by_cases hev:Even k
   · have hsum:∑ i:Fin (k+3),(-1:R) ^ i.val=1:=by
       rcases hev with ⟨m,rfl⟩
       rw [show m+m+3=2 * m+3 by omega];exact hsum_even m
     refine ⟨Finsupp.single (σ (k+2)) ((c:Sing (k+1) PUnit →₀ R) (σ (k+1))),?_⟩
     change _cU R PUnit (k+1) _=(c:Sing (k+1) PUnit →₀ R)
     rw [hd (k+1),hsum,one_smul,← hc_eq]
   · have hodd:Odd k:=Nat.not_even_iff_odd.mp hev
     have hsum:∑ i:Fin (k+2),(-1:R) ^ i.val=1:=by
       rcases hodd with ⟨m,rfl⟩
       rw [show 2 * m+1+2=2 * m+3 by omega];exact hsum_even m
     have hck:_cU R PUnit k (c:Sing (k+1) PUnit →₀ R)=0:=hc
     rw [hc_eq,hd k,hsum,one_smul] at hck
     have hr:(c:Sing (k+1) PUnit →₀ R) (σ (k+1))=0:=by
       simpa using congrArg (fun f:Sing k PUnit →₀ R=>f (σ k)) hck
     have hc0:(c:Sing (k+1) PUnit →₀ R)=0:=by rw [hc_eq,hr,Finsupp.single_zero]
     exact ⟨0, by change _cU R PUnit (k + 1) 0 = (c : Sing (k + 1) PUnit →₀ R); rw [map_zero, hc0]⟩
 cases n with
 | zero=>omega
 | succ k =>
   refine subsingleton_iff.mpr fun a b => ?_
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   rw [Cpx.mkH_eq_mkH_iff]
   exact this k ((SingCpx R PUnit).Z (k+1) |>.sub_mem hx hy)
noncomputable def _c0 {p q : ℕ} (w : Fin (p + 1) → _cW q) : _cW q :=
 ⟨fun j=>((p+1 : ℝ)⁻¹) * ∑ i:Fin (p+1),w i j,by
   constructor
   · intro j;exact mul_nonneg (inv_nonneg.mpr (by positivity))
       (Finset.sum_nonneg fun i _=>(w i).2.1 j)
   · rw [← Finset.mul_sum,Finset.sum_comm]
     have h1:∀ i:Fin (p+1),(∑ j:Fin (q+1),(w i:Fin (q+1) → ℝ) j)=1:=fun i=>(w i).2.2
     simp_rw [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
     have hp:(p+1 : ℝ) ≠ 0:=by positivity
     rw [Nat.cast_add,Nat.cast_one];exact inv_mul_cancel₀ hp⟩
noncomputable def _ct {p q : ℕ} (w : Fin (p + 1) → _cW q) : Sing p (_cW q) where
 toFun t:=⟨fun j=>∑ i:Fin (p+1),t i * w i j,by
   constructor
   · intro j;exact Finset.sum_nonneg fun i _=>mul_nonneg (t.2.1 i) ((w i).2.1 j)
   · rw [Finset.sum_comm]
     have h1:∀ i:Fin (p+1),(∑ j:Fin (q+1),t i * w i j)=t i:=fun i=>by
       rw [← Finset.mul_sum,show (∑ j:Fin (q+1),w i j)=1 from (w i).2.2,mul_one]
     simp_rw [h1]
     exact t.2.2⟩
 continuous_toFun:=Continuous.subtype_mk (continuous_pi fun j =>
   continuous_finsetSum _ fun i _ =>
     ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _
noncomputable def _cz (p : ℕ):Fin (p+1) → _cW p :=
 fun i=>⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
lemma _aQ (p : ℕ):_ct (_cz p)=ContinuousMap.id (_cW p):=by
 ext t j
 change (∑ i:Fin (p+1),t.1 i * Pi.single (M:=fun _ => ℝ) i 1 j)=t.1 j
 simp [Pi.single_apply]
lemma _bv {p q : ℕ} (w : Fin (p + 2) → _cW q) (i : Fin (p + 2)) :
   (_ct w).face i=_ct (w ∘ i.succAbove):=by
 ext t j
 change (∑ k:Fin (p+2),(stdSimplex.map i.succAbove t).1 k * (w k).1 j) =
        (∑ m:Fin (p+1),t.1 m * (w (i.succAbove m)).1 j)
 have hcoord:∀ k:Fin (p+2),(stdSimplex.map i.succAbove t).1 k =
     ∑ m:Fin (p+1),if i.succAbove m=k then t.1 m else 0:=fun k=>by
   change (FunOnFinite.linearMap ℝ ℝ i.succAbove) t.1 k=_
   simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
 simp_rw [hcoord,Finset.sum_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun m _=>by simp [ite_mul]
noncomputable def _cV {p q : ℕ} (w : Fin (p + 1) → _cW q) : ℝ :=
 (Finset.univ.sup' ⟨(0,0),Finset.mem_univ _⟩ fun ij:Fin (p+1) × Fin (p+1) =>
   ‖(w ij.1:Fin (q+1) → ℝ) - (w ij.2:Fin (q+1) → ℝ)‖)
lemma _bf {p q : ℕ} (w : Fin (p + 1) → _cW q) (i j : Fin (p + 1)) :
   ‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ ≤ _cV w :=
 Finset.le_sup' (f:=fun ij:Fin (p+1) × Fin (p+1) =>
   ‖(w ij.1:Fin (q+1) → ℝ) - (w ij.2:Fin (q+1) → ℝ)‖) (Finset.mem_univ (i,j))
lemma _bJ {p q : ℕ} (w : Fin (p + 1) → _cW q) : 0 ≤ _cV w :=
 le_trans (norm_nonneg _) (_bf w 0 0)
lemma _bt {p q : ℕ} (w : Fin (p + 2) → _cW q) (i : Fin (p + 2)) :
   _cV (w ∘ i.succAbove) ≤ _cV w :=
 Finset.sup'_le _ _ fun ⟨a,b⟩ _=>_bf w (i.succAbove a) (i.succAbove b)
lemma _aH {p q : ℕ} (w : Fin (p + 1) → _cW q) (x : _cW q)
   (hx:∃ t:_cW p,_ct w t=x) :
   ‖(_c0 w:Fin (q+1) → ℝ) - (x:Fin (q+1) → ℝ)‖ ≤
   ((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
 have hvert:∀ j:Fin (p+1),
     ‖(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ ≤
     ((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
   intro j
   have hp:(p+1 : ℝ) ≠ 0:=by positivity
   have hdiff:(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ) =
       ((p+1 : ℝ)⁻¹) • ∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
     ext m
     simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
     change ((p+1 : ℝ)⁻¹) * (∑ i,(w i).1 m) - (w j).1 m =
            ((p+1 : ℝ)⁻¹) * ∑ i,((w i).1 m - (w j).1 m)
     rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
       nsmul_eq_mul,mul_sub,Nat.cast_add,Nat.cast_one,inv_mul_cancel_left₀ hp]
   rw [hdiff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
   have hsum : ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ ≤
       ∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by
     calc ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
         ≤ ∑ i:Fin (p+1),‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := norm_sum_le _ _
       _ = ‖(w j:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ +
           ∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ :=
             (Finset.add_sum_erase Finset.univ (fun i => ‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖)
               (Finset.mem_univ j)).symm
       _=∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by simp
   calc ((p+1 : ℝ)⁻¹) * ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
       ≤ ((p+1 : ℝ)⁻¹) * ∑ i ∈ Finset.univ.erase j,_cV w:=by
         gcongr;exact le_trans hsum (Finset.sum_le_sum fun i _=>_bf w i j)
     _=((p+1 : ℝ)⁻¹) * ((p : ℝ) * _cV w):=by
         rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
           Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
     _=((p : ℝ) / (p+1 : ℝ)) * _cV w:=by ring
 rcases hx with ⟨t,rfl⟩
 have hdiff:(_c0 w:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ) =
     ∑ j:Fin (p+1),t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
   ext m
   simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (_c0 w).1 m - ∑ j,t.1 j * (w j).1 m=∑ j,t.1 j * ((_c0 w).1 m - (w j).1 m)
   simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t.2.2,one_mul]
 rw [hdiff]
 calc ‖∑ j:Fin (p+1),t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
     ≤ ∑ j:Fin (p+1),‖t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ := norm_sum_le _ _
   _=∑ j:Fin (p+1),t.1 j * ‖(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by
       refine Finset.sum_congr rfl fun j _=>by
         rw [norm_smul,show ‖t j‖ = t.1 j from Real.norm_of_nonneg (t.2.1 j)]
   _ ≤ ∑ j:Fin (p+1),t.1 j * (((p : ℝ) / (p+1 : ℝ)) * _cV w) :=
       Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hvert j) (t.2.1 j)
   _=((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
       rw [← Finset.sum_mul,show (∑ j:Fin (p+1),t.1 j)=1 from t.2.2,one_mul]
lemma _T {p q : ℕ} (w : Fin (p + 1) → _cW q) (s t : _cW p) :
   dist (_ct w s) (_ct w t) ≤ _cV w:=by
 change ‖(_ct w s:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ)‖ ≤ _cV w
 have hdiff:(_ct w s:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ) =
     ∑ i:Fin (p+1),∑ j:Fin (p+1),
       (s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
   ext m
   simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (∑ i,s.1 i * (w i).1 m) - (∑ j,t.1 j * (w j).1 m) =
          ∑ i,∑ j,s.1 i * t.1 j * ((w i).1 m - (w j).1 m)
   have hs1:(∑ i:Fin (p+1),s.1 i)=1:=s.2.2
   have ht1:(∑ j:Fin (p+1),t.1 j)=1:=t.2.2
   have hL:(∑ i:Fin (p+1),∑ j:Fin (p+1),s.1 i * t.1 j * (w i).1 m) =
       ∑ i:Fin (p+1),s.1 i * (w i).1 m:=Finset.sum_congr rfl fun i _=>by
     rw [← Finset.sum_mul,← Finset.mul_sum,ht1,mul_one]
   have hR:(∑ i:Fin (p+1),∑ j:Fin (p+1),s.1 i * t.1 j * (w j).1 m) =
       ∑ j:Fin (p+1),t.1 j * (w j).1 m:=by
     rw [Finset.sum_comm];refine Finset.sum_congr rfl fun j _ => ?_
     rw [← Finset.sum_mul,← Finset.sum_mul,hs1,one_mul]
   simp_rw [mul_sub,Finset.sum_sub_distrib,hL,hR]
 rw [hdiff]
 calc ‖∑ i,∑ j,(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
     ≤ ∑ i,‖∑ j,(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ := norm_sum_le _ _
   _ ≤ ∑ i,∑ j,‖(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ :=
       Finset.sum_le_sum fun i _=>norm_sum_le _ _
   _ ≤ ∑ i,∑ j,(s.1 i * t.1 j) * _cV w :=
       Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by
         rw [norm_smul,show ‖s i * t j‖ = s.1 i * t.1 j from Real.norm_of_nonneg (mul_nonneg (s.2.1 i) (t.2.1 j))]
         exact mul_le_mul_of_nonneg_left (_bf w i j) (mul_nonneg (s.2.1 i) (t.2.1 j))
   _=_cV w:=by
       have ht1:(∑ j:Fin (p+1),t.1 j)=1:=t.2.2
       have hs1:(∑ i:Fin (p+1),s.1 i)=1:=s.2.2
       have:∀ i:Fin (p+1),(∑ j:Fin (p+1),s.1 i * t.1 j * _cV w)=s.1 i * _cV w:=fun i=>by
         rw [← Finset.sum_mul,← Finset.mul_sum,ht1,mul_one]
       simp_rw [this];rw [← Finset.sum_mul,hs1,one_mul]
noncomputable def _cw (R : Type) [CommRing R] {p q : ℕ} (v : _cW q) :
   ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+2) → _cW q) →₀ R) :=
 Finsupp.lmapDomain R R (fun w:Fin (p+1) → _cW q=>Fin.cons v w)
noncomputable def _c1 (R : Type) [CommRing R] {p q : ℕ} :
   ((Fin (p+2) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R) :=
 Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ i.succAbove) 1
noncomputable def _cx (R : Type) [CommRing R] {p q : ℕ} :
   ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] (Sing p (_cW q) →₀ R) :=
 Finsupp.lmapDomain R R _ct
lemma _bA (R : Type) [CommRing R] {p q : ℕ} (c : (Fin (p + 2) → _cW q) →₀ R) :
   _cx R (_c1 R c)=(SingCpx R (_cW q)).d p (_cx R c):=by
 have:(_cx R (p:=p) (q:=q)).comp (_c1 R) =
     (_cU R (_cW q) p).comp (_cx R):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_c1,_cx,
     Finsupp.linearCombination_single,one_smul,map_sum,map_smul,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_bF]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [_bv]
 exact _lCF this c
lemma _ar (R : Type) [CommRing R] {q : ℕ} (v : _cW q)
   (c:(Fin 1 → _cW q) →₀ R) :
   _c1 R (_cw R v c)=c - (Finsupp.linearCombination R (fun _=>(1:R)) c) •
     Finsupp.single (fun _:Fin 1=>v) 1:=by
 have:(_c1 R (p:=0) (q:=q)).comp (_cw R v) =
     LinearMap.id - (Finsupp.linearCombination R (fun _=>(1:R))).smulRight
       (Finsupp.single (fun _:Fin 1=>v) 1):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_cw,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_c1,Finsupp.linearCombination_single,one_smul,
     Fin.sum_univ_two,Fin.val_zero,pow_zero,Fin.val_one,pow_one,neg_smul,
     LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply]
   have h0:Fin.cons v w ∘ (0:Fin 2).succAbove=w:=by funext i;fin_cases i;rfl
   have h1:Fin.cons v w ∘ (1:Fin 2).succAbove=fun _=>v:=by funext i;fin_cases i;rfl
   rw [Fin.sum_univ_two,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,one_smul,h0,h1,← sub_eq_add_neg]
 exact _lCF this c
lemma _aq (R : Type) [CommRing R] {p q : ℕ} (v : _cW q)
   (c:(Fin (p+2) → _cW q) →₀ R) :
   _c1 R (_cw R v c)=c - _cw R v (_c1 R c):=by
 have:(_c1 R (p:=p+1) (q:=q)).comp (_cw R v) =
     LinearMap.id - (_cw R v).comp (_c1 R):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_cw,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_c1,Finsupp.linearCombination_single,one_smul,
     LinearMap.sub_apply,LinearMap.id_apply,map_sum,map_smul]
   have h0:Fin.cons v w ∘ (0:Fin (p+3)).succAbove=w:=by
     funext i;simp [Fin.succAbove_zero]
   rw [Fin.sum_univ_succ,h0,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg,← Finset.sum_neg_distrib]
   congr 1
   refine Finset.sum_congr rfl fun i _ => ?_
   have hi:Fin.cons v w ∘ i.succ.succAbove=Fin.cons v (w ∘ i.succAbove):=by
     funext k
     refine Fin.cases ?_ ?_ k
     · simp [Fin.succAbove_ne_zero_zero]
     · intro m
       change Fin.cons (α := fun _=>_cW q) v w (i.succ.succAbove m.succ)=w (i.succAbove m)
       rw [show i.succ.succAbove m.succ=(i.succAbove m).succ from by simp [Fin.succAbove];split_ifs <;> rfl];rfl
   rw [hi,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
 exact _lCF this c
lemma _b7 (R : Type) [CommRing R] {p q : ℕ} (c : (Fin (p + 3) → _cW q) →₀ R) :
   _c1 R (_c1 R c)=0:=by
 have:(_c1 R (p:=p) (q:=q)).comp (_c1 R (p:=p+1))=0:=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,LinearMap.zero_apply,Finsupp.lsingle_apply,
     _c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
   let S:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.2.castSucc < x.1
   let T:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.1 ≤ x.2.castSucc
   have hrew:(∑ j:Fin (p+3),(-1:R) ^ j.val •
       ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ j.succAbove ∘ i.succAbove) (1:R)) =
     (∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)) +
     (∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)):=by
     trans ∑ x:Fin (p+3) × Fin (p+2),
         (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)
     · rw [Fintype.sum_prod_type]
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => ?_;rw [smul_smul,pow_add]
     · rw [← Finset.sum_union]
       · congr 1;ext ⟨j,i⟩;simp only [S,T,Finset.mem_union,Finset.mem_filter,
           Finset.mem_univ,true_and]
         exact ⟨fun _=>lt_or_ge i.castSucc j,fun _=>trivial⟩
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ hS hT
         simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hS hT
         exact not_le_of_gt hS hT
   change (∑ j:Fin (p+3),(-1:R) ^ j.val • ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ j.succAbove ∘ i.succAbove) (1:R))=0
   rw [hrew]
   have hbij:∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) •
         Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R) =
       -∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) •
         Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R):=by
     rw [← Finset.sum_neg_distrib]
     refine Finset.sum_bij (fun x hx=>(x.2.castSucc,x.1.pred (by
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx))) ?_ ?_ ?_ ?_
     · intro ⟨j,i⟩ hx
       simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
       change i.val ≤ j.val - 1;rw [Fin.lt_def] at hx;change i.val < j.val at hx;omega
     · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
       simp only [Prod.mk.injEq] at heq
       exact Prod.ext (by simpa using congrArg Fin.succ heq.2) (Fin.castSucc_injective _ heq.1)
     · intro ⟨j,i⟩ hy
       simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hy
       refine ⟨(i.succ,j.castPred (by
         intro h;have:j.val=p+2:=congrArg Fin.val h;have:=i.isLt
         exact absurd hy (by change ¬ j.val ≤ i.val; omega))),
         ?_,by ext <;> simp⟩
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
       change (j.castPred _).castSucc < i.succ;rw [Fin.castSucc_castPred]
       exact Fin.lt_def.mpr (Nat.lt_succ_of_le hy)
     · intro ⟨j,i⟩ hx
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       set j':=j.pred (by intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx)
       have hjj:j=j'.succ:=(Fin.succ_pred j _).symm
       have hle:i.val ≤ j'.val:=by
         have:i.val < j.val:=hx
         have:j.val=j'.val+1:=by rw [hjj];rfl
         omega
       have hcomp:j.succAbove ∘ i.succAbove=i.castSucc.succAbove ∘ j'.succAbove:=by
         funext k;apply Fin.ext
         rw [hjj]
         dsimp [Function.comp_apply,Fin.succAbove]
         split_ifs <;> simp_all [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega
       have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.castSucc.val+j'.val)):=by
         have:j.val+i.val=(i.castSucc.val+j'.val)+1:=by
           have:j.val=j'.val+1:=by rw [hjj];rfl
           rw [this,Fin.val_castSucc];omega
         rw [this,pow_succ,mul_neg_one]
       rw [show w ∘ j.succAbove ∘ i.succAbove=w ∘ (j.succAbove ∘ i.succAbove) from rfl,
         hcomp,hsign,neg_smul]
   rw [hbij,neg_add_cancel]
 exact _lCF this c
noncomputable def _cS (R : Type) [CommRing R] {q : ℕ} :
   ∀ p : ℕ,((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R)
 | 0=>LinearMap.id
 | p+1=>Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
     _cw R (_c0 w) (_cS R p (_c1 R (Finsupp.single w 1)))
lemma _b2 (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (c:(Fin (p+2) → _cW q) →₀ R),
     _c1 R (_cS R (p+1) c)=_cS R p (_c1 R c)
 | 0,c=>by
   have:(_c1 R (p:=0) (q:=q)).comp (_cS R 1)=(_cS R 0).comp (_c1 R):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,
       one_smul,LinearMap.id_apply]
     rw [_ar (R:=R) (q:=q)]
     have hε : Finsupp.linearCombination R (fun _=>(1:R)) (_c1 R (Finsupp.single w 1))=0:=by
       simp [_c1,Fin.sum_univ_two]
     rw [hε,zero_smul,sub_zero]
   exact _lCF this c
 | p+1,c=>by
   have:(_c1 R (p:=p+1) (q:=q)).comp (_cS R (p+2)) =
       (_cS R (p+1)).comp (_c1 R):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,
       one_smul]
     change _c1 R (_cw R (_c0 w) (_cS R (p+1) (_c1 R (Finsupp.single w 1)))) =
       _cS R (p+1) (_c1 R (Finsupp.single w 1))
     rw [_aq,_b2 R p,_b7,map_zero,map_zero,sub_zero]
   exact _lCF this c
noncomputable def _cX (R : Type) [CommRing R] {q : ℕ} :
   ∀ p : ℕ,((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+2) → _cW q) →₀ R)
 | 0=>0
 | p+1=>Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
     _cw R (_c0 w)
       (Finsupp.single w 1 - _cS R (p+1) (Finsupp.single w 1) -
         _cX R p (_c1 R (Finsupp.single w 1)))
lemma _a5 (R : Type) [CommRing R] {q : ℕ} (c : (Fin 1 → _cW q) →₀ R) :
   _c1 R (_cX R 0 c)=c - _cS R 0 c:=by
 simp [_cX,_cS]
lemma _a4 (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (c:(Fin (p+2) → _cW q) →₀ R),
     _c1 R (_cX R (p+1) c)+_cX R p (_c1 R c)=c - _cS R (p+1) c
 | 0,c=>by
   have:(_c1 R (p:=1) (q:=q)).comp (_cX R 1)+(_cX R 0).comp (_c1 R) =
       LinearMap.id - _cS R 1:=by
     apply _bB;intro w
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,_cX,Finsupp.linearCombination_single,
       one_smul,LinearMap.zero_apply,add_zero]
     have hsd:_c1 R (_cS R (0+1) (Finsupp.single w 1))=_cS R 0 (_c1 R (Finsupp.single w 1)) :=
       _b2 R 0 (Finsupp.single w 1)
     rw [_aq,sub_zero,
       map_sub,hsd,show _cS R 0=LinearMap.id from rfl,LinearMap.id_apply,sub_self,map_zero,sub_zero]
   exact _lCF this c
 | p+1,c=>by
   have:(_c1 R (p:=p+2) (q:=q)).comp (_cX R (p+2))+(_cX R (p+1)).comp (_c1 R) =
       LinearMap.id - _cS R (p+2):=by
     apply _bB;intro w
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,_cX,Finsupp.linearCombination_single,
       one_smul]
     change _c1 R (_cw R (_c0 w) (Finsupp.single w 1 - _cS R (p+2) (Finsupp.single w 1) - _cX R (p+1) (_c1 R (Finsupp.single w 1)))) +
         _cX R (p+1) (_c1 R (Finsupp.single w 1))=Finsupp.single w 1 - _cS R (p+2) (Finsupp.single w 1)
     have hsd:_c1 R (_cS R (p+2) (Finsupp.single w 1))=_cS R (p+1) (_c1 R (Finsupp.single w 1)) :=
       _b2 R (p+1) (Finsupp.single w 1)
     rw [_aq,map_sub,map_sub,map_sub,hsd]
     have hih:=_a4 R p (_c1 R (Finsupp.single w 1))
     rw [_b7,map_zero,add_zero] at hih
     have hT:_c1 R (_cX R (p+1) (_c1 R (Finsupp.single w 1))) =
         _c1 R (Finsupp.single w 1) - _cS R (p+1) (_c1 R (Finsupp.single w 1)):=hih
     rw [hT];simp only [map_sub,sub_self,zero_sub,map_neg,neg_neg];abel
   exact _lCF this c
lemma _ab (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (w:Fin (p+1) → _cW q) (u:Fin (p+1) → _cW q),
     u ∈ (_cS R p (Finsupp.single w 1)).support →
     (∀ i,∃ t:_cW p,_ct w t=u i) ∧
     _cV u ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV w
 | 0,w,u,hu=>by
   simp only [_cS,LinearMap.id_apply] at hu
   have heq:u=w:=by
     by_contra h;simp [Finsupp.mem_support_iff,h] at hu
   subst heq
   refine ⟨fun i=>⟨⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩,?_⟩,?_⟩
   · ext m;change (∑ j:Fin 1,Pi.single (M:=fun _ => ℝ) i 1 j * (u j).1 m)=(u i).1 m
     rw [Fin.sum_univ_one,Fin.eq_zero i];simp
   · have:_cV u=0:=le_antisymm
       (Finset.sup'_le _ _ fun ⟨a,b⟩ _=>by rw [Fin.eq_zero a,Fin.eq_zero b,sub_self,norm_zero])
       (_bJ u)
     simp [this]
 | p+1,w,u,hu=>by
   simp only [_cS,Finsupp.linearCombination_single,one_smul,_cw,
     Finsupp.lmapDomain_apply] at hu
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨u',hu',rfl⟩
   have hd_mem:∃ i:Fin (p+2),u' ∈ (_cS R p (Finsupp.single (w ∘ i.succAbove) 1)).support:=by
     simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul] at hu'
     rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu') with ⟨i,_,hi⟩
     exact ⟨i,Finsupp.support_smul hi⟩
   rcases hd_mem with ⟨i,hi⟩
   have ⟨hin_face,hdiam_face⟩:=_ab R p (w ∘ i.succAbove) u' hi
   have hin_w:∀ k:Fin (p+1),∃ t:_cW (p+1),_ct w t=u' k:=fun k=>by
     rcases hin_face k with ⟨t,ht⟩
     refine ⟨_cn p i t,?_⟩
     change (_ct w).face i t=u' k
     rw [_bv];exact ht
   have hcoeff_mono:((p : ℝ) / (p+1 : ℝ)) ≤ (((p+1 : ℕ) : ℝ) / (((p+1 : ℕ) : ℝ)+1)):=by
     push_cast;rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
   refine ⟨fun k => ?_,?_⟩
   · refine Fin.cases ?_ (fun m=>hin_w m) k
     refine ⟨⟨fun _=>((p+2 : ℝ)⁻¹),by
       constructor
       · intro _;exact inv_nonneg.mpr (by positivity)
       · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
         have:(p+2 : ℝ) ≠ 0:=by positivity
         rw [show (↑(p+2) : ℝ)=(p+2 : ℝ) by push_cast;ring];exact mul_inv_cancel₀ this⟩,?_⟩
     ext m;change (∑ r:Fin (p+2),((p+2 : ℝ)⁻¹) * (w r).1 m) =
       ((↑(p+1)+1 : ℝ)⁻¹) * ∑ r:Fin (p+2),(w r).1 m
     rw [← Finset.mul_sum];congr 2;push_cast;ring
   · refine Finset.sup'_le _ _ fun ⟨a,b⟩ _ => ?_
     refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
     · change ‖(_c0 w:Fin (q+1) → ℝ) - (_c0 w:Fin (q+1) → ℝ)‖ ≤ _
       rw [sub_self,norm_zero]
       exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (_bJ w)
     · exact _aH w (u' b') (hin_w b')
     · rw [norm_sub_rev]
       exact _aH w (u' a') (hin_w a')
     · calc ‖(u' a':Fin (q+1) → ℝ) - (u' b':Fin (q+1) → ℝ)‖
           ≤ _cV u':=_bf u' a' b'
         _ ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV (w ∘ i.succAbove):=hdiam_face
         _ ≤ (((p+1 : ℕ) : ℝ) / (((p+1 : ℕ) : ℝ)+1)) * _cV w :=
             mul_le_mul hcoeff_mono (_bt w i) (_bJ _)
               (div_nonneg (by positivity) (by positivity))
noncomputable def _cf (R : Type) [CommRing R] {p q : ℕ} :
   ℕ → ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R)
 | 0=>LinearMap.id
 | m+1=>(_cS R p).comp (_cf R m)
lemma _V (R : Type) [CommRing R] {p q : ℕ} (m : ℕ)
   (w:Fin (p+1) → _cW q) (u:Fin (p+1) → _cW q)
   (hu:u ∈ (_cf R m (Finsupp.single w 1)).support) :
   _cV u ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV w:=by
 induction m generalizing u with
 | zero =>
   simp only [_cf,LinearMap.id_apply,pow_zero,one_mul] at hu ⊢
   have:u=w:=by by_contra h;simp [Finsupp.mem_support_iff,h] at hu
   rw [this]
 | succ m ih =>
   simp only [_cf,LinearMap.comp_apply] at hu
   set c:=_cf R m (Finsupp.single w 1)
   have hc:c=∑ v ∈ c.support,c v • Finsupp.single v (1:R):=by
     conv_lhs=>rw [← Finsupp.sum_single c,Finsupp.sum]
     refine Finset.sum_congr rfl fun v _=>by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hc,map_sum] at hu
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨v,hv,huv⟩
   rw [map_smul] at huv
   have hvu:=(_ab R p w |> fun _=>_ab R p v u
     (Finsupp.support_smul huv)).2
   have hvw:=ih v hv
   calc _cV u ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV v:=hvu
     _ ≤ ((p : ℝ) / (p+1 : ℝ)) * ((((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV w) :=
         mul_le_mul_of_nonneg_left hvw (div_nonneg (by positivity) (by positivity))
     _=(((p : ℝ) / (p+1 : ℝ)) ^ (m+1)) * _cV w:=by rw [pow_succ'];ring
private lemma _bx {q k r : ℕ} (φ : Fin (q + 1) → _cW r) (w : Fin (k + 1) → _cW q) :
   _c0 (_ct φ ∘ w)=_ct φ (_c0 w):=by
 ext j
 change ((k+1 : ℝ)⁻¹) * (∑ i,∑ l,(w i).1 l * (φ l).1 j) =
        ∑ l,(((k+1 : ℝ)⁻¹) * ∑ i,(w i).1 l) * (φ l).1 j
 rw [Finset.sum_comm,Finset.mul_sum]
 refine Finset.sum_congr rfl fun l _=>by rw [← Finset.sum_mul,mul_assoc]
private lemma _bu {q k r : ℕ} (φ : Fin (q + 1) → _cW r) (w : Fin (k + 1) → _cW q) :
   _ct (_ct φ ∘ w)=(_ct φ).comp (_ct w):=by
 ext t j
 change (∑ i,t.1 i * ∑ l,(w i).1 l * (φ l).1 j)=∑ l,(∑ i,t.1 i * (w i).1 l) * (φ l).1 j
 simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc];exact Finset.sum_comm
private lemma _aw (R : Type) [CommRing R] {q k r : ℕ}
   (φ : Fin (q+1) → _cW r) (v:_cW q) (a:(Fin (k+1) → _cW q) →₀ R) :
   Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (_cw R v a) =
   _cw R (_ct φ v)
     (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a):=by
 have:(Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)).comp (_cw R v) =
     (_cw R (_ct φ v)).comp
       (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u)):=by
   apply _bB;intro u
   simp only [LinearMap.comp_apply,_cw,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
   congr 1;funext i;refine Fin.cases rfl (fun _=>rfl) i
 exact _lCF this a
private lemma _a8 (R : Type) [CommRing R] {q k r : ℕ}
   (φ : Fin (q+1) → _cW r) (a:(Fin (k+2) → _cW q) →₀ R) :
   Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) (_c1 R a) =
   _c1 R (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) a):=by
 have:(Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u)).comp (_c1 R) =
     (_c1 R).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
   apply _bB;intro u
   simp only [LinearMap.comp_apply,_c1,
     Finsupp.linearCombination_single,one_smul,map_sum,map_smul,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single];rfl
 exact _lCF this a
private lemma _aU (R : Type) [CommRing R] {q r : ℕ} (φ : Fin (q + 1) → _cW r) :
   ∀ (k : ℕ) (a:(Fin (k+1) → _cW q) →₀ R),
     Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) (_cS R k a) =
     _cS R k (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a)
 | 0,_=>rfl
 | k+1,a=>by
   have:(Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)).comp (_cS R (k+1)) =
       (_cS R (k+1)).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,one_smul]
     rw [show Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1) =
       Finsupp.single (_ct φ ∘ w) 1 by simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]]
     rw [_aw,← _bx,_aU R φ k,_a8]
     simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cS,
       Finsupp.linearCombination_single,one_smul]
   exact _lCF this a
private lemma _a7 (R : Type) [CommRing R] {q r : ℕ} (φ : Fin (q + 1) → _cW r) :
   ∀ (k : ℕ) (a:(Fin (k+1) → _cW q) →₀ R),
     Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (_cX R k a) =
     _cX R k (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a)
 | 0,_=>by simp [_cX]
 | k+1,a=>by
   have:(Finsupp.lmapDomain R R (fun u:Fin (k+3) → _cW q=>_ct φ ∘ u)).comp (_cX R (k+1)) =
       (_cX R (k+1)).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cX,Finsupp.linearCombination_single,one_smul]
     rw [show Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1) =
       Finsupp.single (_ct φ ∘ w) 1 by simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]]
     rw [_aw,← _bx,map_sub,map_sub,
       map_sub (Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u)),
       show Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u) (_cS R (k+1) (Finsupp.single w 1)) =
         _cS R (k+1) (Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1)) from
         _aU R φ (k+1) _,
       _a7 R φ k,_a8]
     simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cX,
       Finsupp.linearCombination_single,one_smul,map_sub]
   exact _lCF this a
private lemma _bP (R : Type) [CommRing R] {q k r : ℕ} (φ : Fin (q + 1) → _cW r)
   (a:(Fin (k+1) → _cW q) →₀ R) :
   (SingCpx.map R (_ct φ)).f k (_cx R a) =
   _cx R (Finsupp.lmapDomain R R (fun w:Fin (k+1) → _cW q=>_ct φ ∘ w) a):=by
 have:((SingCpx.map R (_ct φ)).f k).comp (_cx R) =
     (_cx R).comp (Finsupp.lmapDomain R R (fun w:Fin (k+1) → _cW q=>_ct φ ∘ w)):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,SingCpx.map,_cx,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Sing.map,_bu]
 exact _lCF this a
private lemma _Z {p q : ℕ} (w : Fin (p + 1) → _cW q) :
   _ct w ∘ _cz p=w:=by
 funext i;ext j
 change (∑ k:Fin (p+1),Pi.single (M:=fun _ => ℝ) i 1 k * (w k).1 j)=(w i).1 j
 simp [Pi.single_apply]
noncomputable def _cT (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   Cpx.Hom (SingCpx R X) (SingCpx R X) where
 f p:=Finsupp.linearCombination R fun σ : Sing p X =>
   (SingCpx.map R σ).f p (_cx R (_cS R p (Finsupp.single (_cz p) 1)))
 comm p x:=by
   have:(Finsupp.linearCombination R fun τ : Sing p X =>
       (SingCpx.map R τ).f p (_cx R (_cS R p (Finsupp.single (_cz p) 1)))).comp
         (_cU R X p) =
     (_cU R X p).comp (Finsupp.linearCombination R fun σ : Sing (p+1) X =>
       (SingCpx.map R σ).f (p+1) (_cx R (_cS R (p+1) (Finsupp.single (_cz (p+1)) 1)))):=by
     apply _bB;intro σ
     simp only [LinearMap.comp_apply,_bF,
       Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
     rw [← (SingCpx.map R σ).comm p,← _bA,_b2 R p]
     simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
     refine Finset.sum_congr rfl fun i _ => ?_
     congr 1
     have hfa:_ct (_cz (p+1) ∘ i.succAbove)=_cn p i:=by
       rw [← _bv,_aQ];rfl
     have hn:(SingCpx.map R (_ct (_cz (p+1) ∘ i.succAbove))).f p
           (_cx R (_cS R p (Finsupp.single (_cz p) 1))) =
         _cx R (_cS R p (Finsupp.single (_ct (_cz (p+1) ∘ i.succAbove) ∘ _cz p) 1)):=by
       rw [_bP,_aU];simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     rw [_Z] at hn
     rw [← hn,hfa]
     change (SingCpx.map R (σ.comp (_cn p i))).f p _=_
     rw [SingCpx.map_comp];rfl
   exact _lCF this x
noncomputable def _cY (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   Cpx.Homotopy (Cpx.Hom.id (SingCpx R X)) (_cT R X) where
 s p:=Finsupp.linearCombination R fun σ : Sing p X =>
   (SingCpx.map R σ).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))
 zero x:=by
   have:(_cU R X 0).comp (Finsupp.linearCombination R fun σ : Sing 0 X =>
     (SingCpx.map R σ).f 1 (_cx R (_cX R 0 (Finsupp.single (_cz 0) 1)))) =
     (Cpx.Hom.id (SingCpx R X)).f 0 - (_cT R X).f 0:=by
     apply _bB;intro σ
     simp [_cX,_cT,_cS,_aQ,SingCpx.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single,_cx,Sing.map]
   exact _lCF this x
 succ p x:=by
   have:(_cU R X (p+1)).comp (Finsupp.linearCombination R fun σ : Sing (p+1) X =>
         (SingCpx.map R σ).f (p+2) (_cx R (_cX R (p+1) (Finsupp.single (_cz (p+1)) 1)))) +
       (Finsupp.linearCombination R fun τ : Sing p X =>
         (SingCpx.map R τ).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))).comp
         (_cU R X p) =
     (Cpx.Hom.id (SingCpx R X)).f (p+1) - (_cT R X).f (p+1):=by
     apply _bB;intro σ
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,Finsupp.linearCombination_single,one_smul,
       _bF,map_sum,map_smul,_cT]
     rw [← (SingCpx.map R σ).comm (p+1),← _bA]
     have hTface:(∑ i:Fin (p+2),(-1:R) ^ i.val •
         (SingCpx.map R (σ.face i)).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))) =
       (SingCpx.map R σ).f (p+1) (_cx R (_cX R p (_c1 R (Finsupp.single (_cz (p+1)) 1)))):=by
       simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
       refine Finset.sum_congr rfl fun i _ => ?_
       congr 1
       have hfa:_ct (_cz (p+1) ∘ i.succAbove)=_cn p i:=by
         rw [← _bv,_aQ];rfl
       have hn:(SingCpx.map R (_ct (_cz (p+1) ∘ i.succAbove))).f (p+1)
             (_cx R (_cX R p (Finsupp.single (_cz p) 1))) =
           _cx R (_cX R p (Finsupp.single (_ct (_cz (p+1) ∘ i.succAbove) ∘ _cz p) 1)):=by
         rw [_bP,_a7];simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
       rw [_Z] at hn
       rw [← hn,hfa]
       change (SingCpx.map R (σ.comp (_cn p i))).f (p+1) _=_
       rw [SingCpx.map_comp];rfl
     rw [hTface,← map_add,← map_add,_a4 R p,map_sub,map_sub]
     simp [_cx,_aQ,SingCpx.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single,Sing.map]
   exact _lCF this x
lemma _aZ (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cT R X).f p c ∈ _cq R 𝒰 p:=by
 classical
 change ((_cT R X).f p:(Sing p X →₀ R) →ₗ[R] (Sing p X →₀ R)) c ∈ _cq R 𝒰 p
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
 obtain ⟨i,hi⟩:=hc σ (_fMS hσ)
 intro τ hτ
 have hτs : τ ∈ ((_cT R X).f p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 simp only [_cT,Finsupp.linearCombination_single,one_smul,SingCpx.map,
   Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',_,rfl⟩
 exact ⟨i,by rintro _ ⟨t,rfl⟩;exact hi ⟨τ' t,rfl⟩⟩
lemma _a1 (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cY R X).s p c ∈ _cq R 𝒰 (p+1):=by
 classical
 change ((_cY R X).s p:(Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R)) c ∈ _cq R 𝒰 (p+1)
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
 obtain ⟨i,hi⟩:=hc σ (_fMS hσ)
 intro τ hτ
 have hτs : τ ∈ ((_cY R X).s p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 simp only [_cY,Finsupp.linearCombination_single,one_smul,SingCpx.map,
   Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',_,rfl⟩
 exact ⟨i,by rintro _ ⟨t,rfl⟩;exact hi ⟨τ' t,rfl⟩⟩
noncomputable def _cK (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   ℕ → Cpx.Hom (SingCpx R X) (SingCpx R X)
 | 0=>Cpx.Hom.id _
 | m+1=>Cpx.Hom.comp (_cT R X) (_cK R X m)
lemma _I (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (m p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cK R X m).f p c ∈ _cq R 𝒰 p:=by
 induction m with
 | zero=>exact hc
 | succ m ih=>exact _aZ R 𝒰 p ih
lemma _ac (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i)
   (p : ℕ) (σ : Sing p X) :
   ∃ m : ℕ,(_cK R X m).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
 classical
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric (isCompact_univ (X:=_cW p))
   (fun i=>(hopen i).preimage σ.continuous)
   (fun t _=>let ⟨i,hi⟩:=hcov (σ t);Set.mem_iUnion.mpr ⟨i,hi⟩)
 have hlt1:(p : ℝ) / (p+1 : ℝ) < 1:=by
   rw [div_lt_one (by positivity)];linarith
 have hnn:0 ≤ (p : ℝ) / (p+1 : ℝ):=div_nonneg (by positivity) (by positivity)
 obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one hδ hlt1
 refine ⟨m,?_⟩
 have hiter_eq:∀ (k : ℕ) (c:(Fin (p+1) → _cW p) →₀ R),
     (_cK R X k).f p ((SingCpx.map R σ).f p (_cx R c)) =
     (SingCpx.map R σ).f p (_cx R (_cf R k c)):=by
   intro k;induction k with
   | zero=>intro c;rfl
   | succ k ih =>
     intro c
     change (_cT R X).f p ((_cK R X k).f p ((SingCpx.map R σ).f p (_cx R c))) =
            (SingCpx.map R σ).f p (_cx R (_cS R p (_cf R k c)))
     rw [ih c]
     have:((_cT R X).f p).comp (((SingCpx.map R σ).f p).comp (_cx R)) =
         ((SingCpx.map R σ).f p).comp ((_cx R).comp (_cS R p)):=by
       apply _bB;intro w
       simp only [LinearMap.comp_apply,SingCpx.map,_cx,
         Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cT,
         Finsupp.linearCombination_single,one_smul,Sing.map]
       have hcomp:Finsupp.mapDomain (Sing.map (σ.comp (_ct w)))
             (Finsupp.mapDomain _ct (_cS R p (Finsupp.single (_cz p) 1))) =
           Finsupp.mapDomain (Sing.map σ) (Finsupp.mapDomain (Sing.map (_ct w))
             (Finsupp.mapDomain _ct (_cS R p (Finsupp.single (_cz p) 1)))):=by
         rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp];rfl
       rw [hcomp]
       congr 1
       have hm:=_bP R w (_cS R p (Finsupp.single (_cz p) 1))
       simp only [SingCpx.map,_cx,Finsupp.lmapDomain_apply] at hm
       rw [hm]
       congr 1
       have hsd:=_aU R w p (Finsupp.single (_cz p) 1)
       simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_Z] at hsd
       exact hsd
     exact _lCF this (_cf R k c)
 have h1:=hiter_eq m (Finsupp.single (_cz p) 1)
 have hlhs:(SingCpx.map R σ).f p (_cx R (Finsupp.single (_cz p) 1))=Finsupp.single σ 1:=by
   simp [_cx,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_aQ,
     SingCpx.map,Sing.map]
 rw [hlhs] at h1
 intro τ hτ
 have hτs : τ ∈ ((_cK R X m).f p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 rw [h1] at hτs
 simp only [SingCpx.map,_cx,Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',hτ',rfl⟩
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ') with ⟨u,hu,rfl⟩
 have hdiam_u:_cV u < δ := by
   calc _cV u ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV (_cz p) :=
         _V R m (_cz p) u hu
     _ ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * 1:=by
         refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hnn m)
         refine Finset.sup'_le _ _ fun ⟨a,b⟩ _ => ?_
         refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
         change |Pi.single (M:=fun _ => ℝ) a 1 k - Pi.single (M:=fun _ => ℝ) b 1 k| ≤ 1
         simp only [Pi.single_apply]
         split_ifs <;> norm_num
     _ < δ := by linarith
 let t0:_cW p:=⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
 obtain ⟨i,hi⟩:=hleb (_ct u t0) (Set.mem_univ _)
 exact ⟨i,by
   rintro _ ⟨t,rfl⟩
   exact hi (Metric.mem_ball.mpr (lt_of_le_of_lt (_T u t t0) hdiam_u))⟩
noncomputable def _cL (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m : ℕ) (p : ℕ) :
   (Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R) :=
 ∑ r ∈ Finset.range m,((_cY R X).s p).comp ((_cK R X r).f p)
lemma _bd (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m : ℕ)
   (x:Sing 0 X →₀ R) :
   _cU R X 0 (_cL R X m 0 x)=x - (_cK R X m).f 0 x:=by
 induction m with
 | zero=>simp [_cL,_cK,Cpx.Hom.id]
 | succ m ih =>
   have hstep:_cL R X (m+1) 0 x=_cL R X m 0 x+(_cY R X).s 0 ((_cK R X m).f 0 x):=by
     simp [_cL,Finset.sum_range_succ]
   have htc:_cU R X 0 ((_cY R X).s 0 ((_cK R X m).f 0 x)) =
       (_cK R X m).f 0 x - (_cT R X).f 0 ((_cK R X m).f 0 x) :=
     (_cY R X).zero ((_cK R X m).f 0 x)
   rw [hstep,map_add,ih,htc]
   change x - (_cK R X m).f 0 x+((_cK R X m).f 0 x - (_cT R X).f 0 ((_cK R X m).f 0 x)) =
          x - (_cT R X).f 0 ((_cK R X m).f 0 x)
   abel
lemma _bc (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m p : ℕ)
   (x:Sing (p+1) X →₀ R) :
   _cU R X (p+1) (_cL R X m (p+1) x)+_cL R X m p (_cU R X p x) =
   x - (_cK R X m).f (p+1) x:=by
 induction m with
 | zero=>simp [_cL,_cK,Cpx.Hom.id]
 | succ m ih =>
   have hstep1:_cL R X (m+1) (p+1) x =
       _cL R X m (p+1) x+(_cY R X).s (p+1) ((_cK R X m).f (p+1) x):=by
     simp [_cL,Finset.sum_range_succ]
   have hstep2:_cL R X (m+1) p (_cU R X p x) =
       _cL R X m p (_cU R X p x)+(_cY R X).s p ((_cK R X m).f p (_cU R X p x)):=by
     simp [_cL,Finset.sum_range_succ]
   rw [hstep1,hstep2,map_add,(_cK R X m).comm p x]
   have htc:_cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
       (_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x)) =
       (_cK R X m).f (p+1) x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x) :=
     (_cY R X).succ p ((_cK R X m).f (p+1) x)
   calc _cU R X (p+1) (_cL R X m (p+1) x) +
         _cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
         (_cL R X m p (_cU R X p x)+(_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x)))
       = (_cU R X (p+1) (_cL R X m (p+1) x)+_cL R X m p (_cU R X p x)) +
         (_cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
           (_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x))):=by abel
     _=(x - (_cK R X m).f (p+1) x) +
         ((_cK R X m).f (p+1) x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x)):=by
           rw [ih,htc]
     _=x - (_cK R X (m+1)).f (p+1) x:=by
           change _=x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x);abel
theorem _v (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 𝒱 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i)
   (hle:∀ i,𝒰 i ⊆ 𝒱 i) :
   Cpx.QuasiIso (_bQ R 𝒱).incl:=by
 classical
 have hmOf_def : ∀ (p : ℕ), {m : Sing p X → ℕ // True} := fun _ => ⟨fun _ => 0, trivial⟩
 let mOf:(p : ℕ) → Sing p X → ℕ :=
   Nat.rec
     (fun σ => Nat.find (_ac R 𝒰 hopen hcov 0 σ))
     (fun p prev σ =>
       max (Nat.find (_ac R 𝒰 hopen hcov (p+1) σ))
         (Finset.univ.sup fun i:Fin (p+2)=>prev (σ.face i)))
 have hU_le_V:∀ p,_cq R 𝒰 p ≤ _cq R 𝒱 p:=fun p c hc σ hσ =>
   let ⟨i,hi⟩:=hc σ hσ;⟨i,le_trans hi (hle i)⟩
 have hmOf_spec:∀ p σ,(_cK R X (mOf p σ)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
   intro p σ
   have hle':Nat.find (_ac R 𝒰 hopen hcov p σ) ≤ mOf p σ := by
     cases p with | zero=>exact le_rfl | succ k=>exact le_max_left _ _
   set k:=Nat.find (_ac R 𝒰 hopen hcov p σ)
   have hk:(_cK R X k).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p :=
     Nat.find_spec (_ac R 𝒰 hopen hcov p σ)
   have hsplit:∀ d,(_cK R X (k+d)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
     intro d;induction d with | zero=>exact hk | succ d ih=>exact _aZ R 𝒰 p ih
   simpa [Nat.add_sub_of_le hle'] using hsplit (mOf p σ - k)
 have hmOf_face_le:∀ p (σ : Sing (p+1) X) (i:Fin (p+2)),
     mOf p (σ.face i) ≤ mOf (p+1) σ := fun p σ i=>by
   change mOf p (σ.face i) ≤ max (Nat.find (_ac R 𝒰 hopen hcov (p+1) σ))
     (Finset.univ.sup fun j:Fin (p+2)=>mOf p (σ.face j))
   exact le_trans (Finset.le_sup (f:=fun j:Fin (p+2)=>mOf p (σ.face j)) (Finset.mem_univ i))
     (le_max_right _ _)
 let D (p : ℕ):(Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R) :=
   Finsupp.linearCombination R fun σ : Sing p X=>_cL R X (mOf p σ) p (Finsupp.single σ 1)
 have hD_V : ∀ p {c}, c ∈ _cq R 𝒱 p → D p c ∈ _cq R 𝒱 (p + 1) := by
   intro p c hc
   rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
   refine Submodule.sum_mem _ fun σ hσ => ?_
   have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul]
   refine Submodule.smul_mem _ _ ?_
   simp only [D,Finsupp.linearCombination_single,one_smul,_cL,LinearMap.sum_apply,
     LinearMap.comp_apply]
   refine Submodule.sum_mem _ fun r _ => ?_
   apply _a1 R 𝒱 p
   apply _I R 𝒱 r p
   exact fun τ hτ => by
     have hτσ : τ = σ := by by_contra h;simp [h] at hτ
     rw [hτσ];exact hc σ (Finsupp.mem_support_iff.mp hσ)
 let ρ_fun (p : ℕ):(Sing p X →₀ R) →ₗ[R] (Sing p X →₀ R) :=
   match p with
   | 0=>LinearMap.id - (_cU R X 0).comp (D 0)
   | p+1=>LinearMap.id - (_cU R X (p+1)).comp (D (p+1)) - (D p).comp (_cU R X p)
 have hρ_comm:∀ p x,ρ_fun p (_cU R X p x)=_cU R X p (ρ_fun (p+1) x):=by
   intro p x;cases p with
   | zero =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
     rw [show _cU R X 0 (_cU R X (0+1) (D (0+1) x))=0 from LinearMap.congr_fun (_aN R X 0) (D 1 x),sub_zero]
   | succ k =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
     rw [show _cU R X k (_cU R X (k+1) x)=0 from LinearMap.congr_fun (_aN R X k) x,
         show _cU R X (k+1) (_cU R X (k+2) (D (k+2) x))=0 from _lCF (_aN R X (k+1)) (D (k+2) x),
         map_zero,sub_zero,sub_zero]
 have hDIter_diff_small:∀ (p k m : ℕ) (σ : Sing p X),k ≤ m →
     (_cK R X k).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p →
     _cL R X m p (Finsupp.single σ 1) - _cL R X k p (Finsupp.single σ 1) ∈ _cq R 𝒰 (p+1):=by
   intro p k m σ hkm hk
   have hsplit:∀ d,_cL R X (k+d) p (Finsupp.single σ 1) -
       _cL R X k p (Finsupp.single σ 1) ∈ _cq R 𝒰 (p+1):=by
     intro d;induction d with
     | zero=>simp
     | succ d ih =>
       have hstep:_cL R X (k+(d+1)) p (Finsupp.single σ 1) =
           _cL R X (k+d) p (Finsupp.single σ 1) +
           (_cY R X).s p ((_cK R X (k+d)).f p (Finsupp.single σ 1)):=by
         dsimp [_cL];rw [show k+(d+1)=(k+d)+1 by omega,Finset.sum_range_succ];rfl
       rw [hstep,add_sub_right_comm]
       refine _sAM _ ih (_a1 R 𝒰 p ?_)
       have:∀ e,(_cK R X (k+e)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
         intro e;induction e with | zero=>exact hk | succ e ihe=>exact _aZ R 𝒰 p ihe
       exact this d
   simpa [Nat.add_sub_of_le hkm] using hsplit (m - k)
 have hρ_mem:∀ p c,ρ_fun p c ∈ _cq R 𝒱 p:=fun p c=>by
   apply hU_le_V p
   rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
   refine Submodule.sum_mem _ fun σ _ => ?_
   have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
   cases p with
   | zero =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
       D,Finsupp.linearCombination_single,one_smul]
     rw [_bd,sub_sub_cancel];exact hmOf_spec 0 σ
   | succ k =>
     set m:=mOf (k+1) σ
     have h1 : ρ_fun (k+1) (Finsupp.single σ 1) =
         (_cK R X m).f (k+1) (Finsupp.single σ 1) +
         (_cL R X m k (_cU R X k (Finsupp.single σ 1)) -
           D k (_cU R X k (Finsupp.single σ 1))):=by
       simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
       have hDσ : D (k+1) (Finsupp.single σ 1)=_cL R X m (k+1) (Finsupp.single σ 1):=by
         simp [D,m]
       rw [hDσ]
       have hiter:=_bc R X m k (Finsupp.single σ 1)
       change _cU R X (k+1) _+_cL R X m k (_cU R X k _)=_ at hiter
       have hsub:Finsupp.single σ 1 - _cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)) =
           (_cK R X m).f (k+1) (Finsupp.single σ 1) +
           _cL R X m k (_cU R X k (Finsupp.single σ 1)):=by
         calc _=(_cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)) +
                   _cL R X m k (_cU R X k (Finsupp.single σ 1)) +
                   (_cK R X m).f (k+1) (Finsupp.single σ 1)) -
                   _cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)):=by rw [hiter];abel
           _=_:=by abel
       rw [hsub];abel
     rw [h1]
     refine _sAM _ (hmOf_spec (k+1) σ) ?_
     rw [_bF,map_sum,map_sum,← Finset.sum_sub_distrib]
     refine Submodule.sum_mem _ fun i _ => ?_
     rw [map_smul,map_smul,← smul_sub]
     refine Submodule.smul_mem _ _ ?_
     have hDi:D k (Finsupp.single (σ.face i) 1) =
         _cL R X (mOf k (σ.face i)) k (Finsupp.single (σ.face i) 1):=by simp [D]
     rw [hDi]
     exact hDIter_diff_small k (mOf k (σ.face i)) m (σ.face i)
       (hmOf_face_le k σ i) (hmOf_spec k (σ.face i))
 let ρ : Cpx.Hom (SingCpx R X) (_bQ R 𝒱).toCpx :=
   { f := fun p => (ρ_fun p).codRestrict (_cq R 𝒱 p) (hρ_mem p)
     comm:=fun p x=>Subtype.ext (hρ_comm p x) }
 let e:Cpx.HomotopyEquiv (_bQ R 𝒱).toCpx (SingCpx R X) :=
   { toFun := (_bQ R 𝒱).incl
     invFun := ρ
     left_inv := {
       s:=fun p=>(-(D p).comp (_cq R 𝒱 p).subtype).codRestrict (_cq R 𝒱 (p+1))
         (fun x=>Submodule.neg_mem _ (hD_V p x.2))
       zero:=fun x=>Subtype.ext (by
         change _cU R X 0 (-D 0 x.1) = ρ_fun 0 x.1 - x.1
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel)
       succ:=fun p x=>Subtype.ext (by
         change _cU R X (p+1) (-D (p+1) x.1)+(-D p (_cU R X p x.1)) = ρ_fun (p+1) x.1 - x.1
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel) }
     right_inv := {
       s:=fun p => -D p
       zero:=fun x=>by
         change _cU R X 0 (-D 0 x) = ρ_fun 0 x - x
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel
       succ:=fun p x=>by
         change _cU R X (p+1) (-D (p+1) x)+(-D p (_cU R X p x)) = ρ_fun (p+1) x - x
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel } }
 exact e.quasiIso
lemma _4 (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i) :
   Cpx.QuasiIso (_bQ R 𝒰).incl :=
 _v R 𝒰 𝒰 hopen hcov (fun _=>le_rfl)
lemma Cpx.SES.five_lemma_hom {k : Type} [Field k]
   {A B C A' B' C' : Cpx k} (S : Cpx.SES A B C) (S' : Cpx.SES A' B' C')
   (fA:Cpx.Hom A A') (fB:Cpx.Hom B B') (fC:Cpx.Hom C C')
   (hi:∀ n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))
   (hp:∀ n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))
   (hA:Cpx.QuasiIso fA) (hB:Cpx.QuasiIso fB) :
   Cpx.QuasiIso fC:=by
 intro n
 cases n with
 | zero =>
   exact Cpx.five_lemma
     (S.i.mapH 0) (S.p.mapH 0) (0:C.H 0 →ₗ[k] PUnit) (0:PUnit →ₗ[k] PUnit)
     (S'.i.mapH 0) (S'.p.mapH 0) (0:C'.H 0 →ₗ[k] PUnit) (0:PUnit →ₗ[k] PUnit)
     (fA.mapH 0) (fB.mapH 0) (fC.mapH 0) (LinearMap.id) (LinearMap.id)
     (S.exact_B 0)
     (by rw [LinearMap.range_eq_top.mpr S.p_mapH_zero_surj,LinearMap.ker_zero])
     (by ext x;simp)
     (S'.exact_B 0)
     (by rw [LinearMap.range_eq_top.mpr S'.p_mapH_zero_surj,LinearMap.ker_zero])
     (by ext x;simp)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (fun x=>by induction x using Cpx.H_ind with | h b hb=>simp [hp])
     (fun _=>rfl) (fun _=>rfl)
     (hA 0).2 (hB 0) Function.bijective_id Function.injective_id
 | succ m =>
   exact Cpx.five_lemma
     (S.i.mapH (m+1)) (S.p.mapH (m+1)) (S.delta m) (S.i.mapH m)
     (S'.i.mapH (m+1)) (S'.p.mapH (m+1)) (S'.delta m) (S'.i.mapH m)
     (fA.mapH (m+1)) (fB.mapH (m+1)) (fC.mapH (m+1)) (fA.mapH m) (fB.mapH m)
     (S.exact_B (m+1)) (S.exact_C m) (S.exact_A m)
     (S'.exact_B (m+1)) (S'.exact_C m) (S'.exact_A m)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (fun x=>by induction x using Cpx.H_ind with | h b hb=>simp [hp])
     (fun x=>_lCF (S.delta_nat S' fA fB fC hi hp m) x)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (hA (m+1)).2 (hB (m+1)) (hA m) (hB m).1
theorem _ai {k : Type} [Field k] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hcov:∀ x:X,x ∈ interior A ∨ x ∈ interior B) (n : ℕ) :
   Function.Bijective (RelH.map k n (_bR B)
     (A := {x : B | (x : X) ∈ A}) (B := A) (fun _ hx => hx)) := by
 let 𝒰 : Bool → Set X:=fun b=>if b then interior A else interior B
 let 𝒱 : Bool → Set X:=fun b=>if b then A else B
 have hq:Cpx.QuasiIso (_bQ k 𝒱).incl :=
   _v k 𝒰 𝒱 (fun b=>by cases b <;> exact isOpen_interior)
     (fun x=>by rcases hcov x with h | h;exact ⟨true,h⟩;exact ⟨false,h⟩)
     (fun b=>by cases b <;> exact interior_subset)
 let A_in_V:Cpx.SubCpx (_bQ k 𝒱).toCpx :=
   { sub := fun p => (_ch k A p).comap (_cq k 𝒱 p).subtype
     d_mem:=fun p x hx=>(_bI k A).d_mem p hx }
 let fA:Cpx.Hom A_in_V.toCpx (_bI k A).toCpx :=
   { f := fun p =>
       { toFun := fun x => ⟨x.1.1, x.2⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 have hfA_q:Cpx.QuasiIso fA:=fun m=>by
   have hbij:∀ p,Function.Bijective (fA.f p):=fun p =>
     ⟨fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:_ch k A p=>z.1) h)),
      fun ⟨c,hc⟩=>⟨⟨⟨c,fun σ hσ => ⟨true,hc σ hσ⟩⟩,hc⟩,Subtype.ext rfl⟩⟩
   exact (LinearEquiv.ofBijective (fA.mapH m) (by
     constructor
     · intro a b hab;induction a using Cpx.H_ind with | h x hx =>
       induction b using Cpx.H_ind with | h y hy =>
       rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff] at hab
       rw [Cpx.mkH_eq_mkH_iff]
       rcases hab with ⟨w,hw⟩
       exact ⟨(hbij (m+1)).2 w |>.choose,(hbij m).1 (by
         change (fA.f m) ((A_in_V.toCpx.d m) _)=(fA.f m) (x - y)
         rw [fA.comm m,((hbij (m+1)).2 w).choose_spec,hw];rfl)⟩
     · intro c;induction c using Cpx.H_ind with | h x hx =>
       rcases (hbij m).2 x with ⟨y,hy⟩
       have hyZ:y ∈ A_in_V.toCpx.Z m:=by
         cases m with
         | zero=>trivial
         | succ r=>exact (hbij r).1 (by rw [fA.comm r,hy,hx,map_zero])
       exact ⟨A_in_V.toCpx.mkH m y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩)).bijective
 let fC:Cpx.Hom A_in_V.quotCpx (RelCpx k X A) :=
   { f := fun p => Submodule.mapQ _ _ (_cq k 𝒱 p).subtype (fun _ hx => hx)
     comm:=fun p x=>by refine Quotient.inductionOn' x fun c=>rfl }
 have hfC_q:Cpx.QuasiIso fC :=
   Cpx.SES.five_lemma_hom A_in_V.ses (_bI k A).ses fA (_bQ k 𝒱).incl fC
     (fun _ _=>rfl) (fun _ _=>rfl) hfA_q hq
 let g : Cpx.Hom (RelCpx k B {x : B | (x : X) ∈ A}) A_in_V.quotCpx :=
   { f := fun p => Submodule.mapQ _ _
       ((Finsupp.lmapDomain k k (Sing.map (_bR B))).codRestrict (_cq k 𝒱 p) (fun c τ hτ => by
         classical
         have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR B)) c).support :=
           Finsupp.mem_support_iff.mpr hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,_,rfl⟩
         exact ⟨false,by rintro _ ⟨t,rfl⟩;exact (σ t).2⟩))
       (fun c hc τ hτ => by
         classical
         have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR B)) c).support :=
           Finsupp.mem_support_iff.mpr hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
         rintro _ ⟨t,rfl⟩;exact hc σ (_fMS hσ) ⟨t,rfl⟩)
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c => ?_
       exact congrArg (Submodule.Quotient.mk (p:=A_in_V.sub p))
         (Subtype.ext ((SingCpx.map k (_bR B)).comm p c)) }
 have hg_bij:∀ p,Function.Bijective (g.f p):=fun p=>by
   classical
   constructor
   · intro x y h
     refine Quotient.inductionOn' x (fun c₁ h => ?_) h
     refine Quotient.inductionOn' y (fun c₂ h => ?_) h
     change (Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) c₁,_⟩ :
         A_in_V.quotCpx.obj p) =
            Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) c₂,_⟩ at h
     have hsub:Finsupp.lmapDomain k k (Sing.map (_bR B)) (c₁ - c₂) ∈ _ch k A p:=by
       have h0:g.f p (Submodule.Quotient.mk (c₁ - c₂))=0 :=
         (map_sub (g.f p)
           (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) c₁)
           (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) c₂)).trans
           (sub_eq_zero.mpr h)
       exact (Submodule.Quotient.mk_eq_zero (A_in_V.sub p)).mp h0
     apply sub_eq_zero.mp
     change (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) (c₁ - c₂)) = 0
     rw [Submodule.Quotient.mk_eq_zero]
     intro σ hσ
     have hinj:Function.Injective (Sing.map (_bR B) (p:=p)):=by
       intro s1 s2 hs;ext t;exact congrArg (fun f:Sing p X=>f t) hs
     have hmem:(Finsupp.lmapDomain k k (Sing.map (_bR B)) (c₁ - c₂))
         (Sing.map (_bR B) σ) ≠ 0:=by
       rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj]
       exact hσ
     rintro _ ⟨t,rfl⟩
     exact hsub _ hmem ⟨t,rfl⟩
   · intro y
     refine Quotient.inductionOn' y fun ⟨c,hc⟩ => ?_
     have hc':(c:Sing p X →₀ k) ∈ _ch k A p ⊔ _ch k B p:=by
       have h2:(c:Sing p X →₀ k) ∈ _cq k 𝒱 p:=hc
       rwa [_aI] at h2
     obtain ⟨a,ha,b,hb,hab⟩:=(Submodule.mem_sup (p:=_ch k A p) (p':=_ch k B p)).mp hc'
     rcases (_Q k B p).2 ⟨b,hb⟩ with ⟨b',hb'⟩
     refine ⟨Submodule.Quotient.mk b',?_⟩
     change (Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) b',_⟩ :
         A_in_V.quotCpx.obj p) =
            Submodule.Quotient.mk ⟨c,hc⟩
     rw [← sub_eq_zero]
     have heq:Finsupp.lmapDomain k k (Sing.map (_bR B)) b' - c = -a:=by
       have hbv:Finsupp.lmapDomain k k (Sing.map (_bR B)) b'=b:=congrArg Subtype.val hb'
       rw [hbv];rw [show (c:Sing p X →₀ k)=a+b from hab.symm];abel
     exact (Submodule.Quotient.mk_eq_zero _).mpr (by
       change Finsupp.lmapDomain k k (Sing.map (_bR B)) b' - c ∈ _ch k A p
       rw [heq];exact Submodule.neg_mem _ ha)
 have hcomp : RelCpx.map k (_bR B) (A := {x : B | (x : X) ∈ A}) (B := A) (fun _ hx => hx) =
     Cpx.Hom.comp fC g:=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x
   refine Quotient.inductionOn' x fun c=>rfl
 change Function.Bijective ((RelCpx.map k (_bR B) _).mapH n)
 rw [hcomp,Cpx.Hom.mapH_comp]
 have hg_q:Function.Bijective (g.mapH n):=by
   constructor
   · intro a b hab;induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff] at hab
     rw [Cpx.mkH_eq_mkH_iff]
     rcases hab with ⟨w,hw⟩
     rcases (hg_bij (n+1)).2 w with ⟨v,hv⟩
     refine ⟨v,(hg_bij n).1 (by rw [g.comm n,hv,hw,map_sub])⟩
   · intro c;induction c using Cpx.H_ind with | h x hx =>
     rcases (hg_bij n).2 x with ⟨y,hy⟩
     have hyZ : y ∈ (RelCpx k B {x : B | (x : X) ∈ A}).Z n := by
       cases n with
       | zero=>trivial
       | succ r=>exact (hg_bij r).1 (by rw [g.comm r,hy,hx,map_zero])
     exact ⟨(RelCpx k B {x : B | (x : X) ∈ A}).mkH n y hyZ, by rw [Cpx.Hom.mapH_mkH]; congr 1⟩
 exact (hfC_q n).comp hg_q
noncomputable def _cJ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X) :
   Cpx.Hom (SingCpx R (U ∩ V:Set X)) (_cB R U V) :=
 Cpx.Hom.comp (_cC R U V).i (_bG R (U ∩ V))
noncomputable def _cR (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (U V:Set X) :
   Cpx.SES (_bI R (U ∩ V)).toCpx (_cB R U V)
     (_bQ R (fun b:Bool=>if b then U else V)).toCpx :=
 _cC R U V
noncomputable def _b0 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R where
 obj p:=((Sing p X →₀ R) ⧸ _ch R A p) × ((Sing p X →₀ R) ⧸ _ch R B p)
 add _:=inferInstance
 mod _:=inferInstance
 d p:=LinearMap.prodMap ((RelCpx R X A).d p) ((RelCpx R X B).d p)
 dd p:=by
   apply LinearMap.ext;rintro ⟨a,b⟩
   exact Prod.ext (_lCF ((RelCpx R X A).dd p) a)
                  (_lCF ((RelCpx R X B).dd p) b)
noncomputable def _aX (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R :=
 (_bQ R (fun b:Bool=>if b then A else B)).quotCpx
noncomputable def _b1 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) :
   Cpx.SES (RelCpx R X (A ∩ B)) (_b0 R A B) (_aX R A B) where
 i :=
   { f := fun p =>
       { toFun := fun z =>
           (Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ _ hx=>(hc σ hσ hx).1) z,
            Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ _ hx=>(hc σ hσ hx).2) z)
         map_add':=fun x y=>Prod.ext (map_add _ x y) (map_add _ x y)
         map_smul':=fun r x=>Prod.ext (map_smul _ r x) (map_smul _ r x) }
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c=>rfl }
 p :=
   { f := fun p =>
       let pA:((Sing p X →₀ R) ⧸ _ch R A p) →ₗ[R]
           ((Sing p X →₀ R) ⧸ _cq R (fun b:Bool=>if b then A else B) p) :=
         Submodule.mapQ _ _ LinearMap.id (fun _ hc=>by
           rw [_aI];exact Submodule.mem_sup_left hc)
       let pB:((Sing p X →₀ R) ⧸ _ch R B p) →ₗ[R]
           ((Sing p X →₀ R) ⧸ _cq R (fun b:Bool=>if b then A else B) p) :=
         Submodule.mapQ _ _ LinearMap.id (fun _ hc=>by
           rw [_aI];exact Submodule.mem_sup_right hc)
       pA.coprod (-pB)
     comm:=fun p ⟨x,y⟩=>by
       refine Quotient.inductionOn' x fun a=>Quotient.inductionOn' y fun b => ?_
       have hdm:_cq R (fun b:Bool=>if b then A else B) (p+1) ≤
           Submodule.comap (_cU R X p) (_cq R (fun b:Bool=>if b then A else B) p) :=
         fun _ hx=>(_bQ R (fun b:Bool=>if b then A else B)).d_mem p hx
       change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) (_cU R X p a) +
              -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) (_cU R X p b)) =
              (Submodule.mapQ _ _ (_cU R X p) hdm)
                (Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) (p+1)) a +
                -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) (p+1)) b))
       rw [map_add,map_neg];rfl }
 i_inj p z1 z2 h:=by
   refine Quotient.inductionOn' z1 (fun a h => ?_) h
   refine Quotient.inductionOn' z2 (fun b h => ?_) h
   have h1:a - b ∈ _ch R A p :=
     (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.fst h))
   have h2:a - b ∈ _ch R B p :=
     (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.snd h))
   exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr fun σ hσ y hy=>⟨h1 σ hσ hy,h2 σ hσ hy⟩)
 p_surj p z:=by
   refine Quotient.inductionOn' z fun c => ?_
   exact ⟨(Submodule.Quotient.mk c,0),by
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) c +
       -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) 0)=_
     simp;rfl⟩
 exact p:=by
   ext ⟨x,y⟩
   refine Quotient.inductionOn' x fun a=>Quotient.inductionOn' y fun b => ?_
   constructor
   · rintro ⟨z,hz⟩
     refine Quotient.inductionOn' z (fun (c:Sing p X →₀ R) hz => ?_) hz
     have h1:c - a ∈ _ch R A p :=
       (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.fst hz))
     have h2:c - b ∈ _ch R B p :=
       (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.snd hz))
     have hsub_eq:a - b=(c - b) + -(c - a):=by abel
     have hmem:a - b ∈ _cq R (fun b:Bool=>if b then A else B) p:=by
       rw [hsub_eq,_aI,Submodule.mem_sup]
       exact ⟨-(c - a),Submodule.neg_mem _ h1,c - b,h2,by abel⟩
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) a +
            -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) b)=0
     rw [← sub_eq_add_neg,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
     exact hmem
   · intro hab
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) a +
            -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) b)=0 at hab
     rw [← sub_eq_add_neg,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero,
         _aI,Submodule.mem_sup] at hab
     rcases hab with ⟨u,hu,v,hv,huv⟩
     refine ⟨Submodule.Quotient.mk (a - u),?_⟩
     refine Prod.ext ?_ ?_
     · change Submodule.Quotient.mk (a - u)=Submodule.Quotient.mk a
       rw [← sub_eq_zero]
       change Submodule.Quotient.mk (a - u - a)=0
       rw [Submodule.Quotient.mk_eq_zero]
       have:a - u - a = -u:=by abel
       rw [this];exact Submodule.neg_mem _ hu
     · change Submodule.Quotient.mk (a - u)=Submodule.Quotient.mk b
       rw [← sub_eq_zero]
       change Submodule.Quotient.mk (a - u - b)=0
       rw [Submodule.Quotient.mk_eq_zero]
       have:a - u - b=v:=by
         have:a - b=u+v:=huv.symm
         calc a - u - b=(a - b) - u:=by abel
           _=(u+v) - u:=by rw [this]
           _=v:=by abel
       rw [this];exact hv
abbrev _cH (d : ℕ):=Metric.sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1
noncomputable def _ca (d : ℕ):EuclideanSpace ℝ (Fin (d+2)) :=
 EuclideanSpace.single (Fin.last (d+1)) (1 : ℝ)
noncomputable def _cg (d : ℕ):EuclideanSpace ℝ (Fin (d+2)) :=
 EuclideanSpace.single (Fin.last (d+1)) (-1 : ℝ)
def _b4 (d : ℕ):Set (_cH (d+1)) :=
 {x | x.1 ≠ _cg d}
def _b3 (d : ℕ):Set (_cH (d+1)) :=
 {x | x.1 ≠ _ca d}
lemma _av (d : ℕ):IsOpen (_b4 d) :=
 isOpen_ne.preimage continuous_subtype_val
lemma _au (d : ℕ):IsOpen (_b3 d) :=
 isOpen_ne.preimage continuous_subtype_val
lemma _o (d : ℕ):_b4 d ∪ _b3 d=Set.univ:=by
 ext x;simp only [_b4,_b3,Set.mem_union,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
 by_contra h;push Not at h
 have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) (h.1.symm.trans h.2)
 simp [_cg,_ca] at this;norm_num at this
lemma _G (d : ℕ):ContractibleSpace (_b4 d):=by
 let np:_b4 d:=⟨⟨_ca d,by simp [_ca]⟩,by
   intro h
   have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
   simp [_ca,_cg] at this;norm_num at this⟩
 have hne:∀ (t:unitInterval) (x:_b4 d),
     (1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d ≠ 0:=by
   intro t x h0
   by_cases ht1:(t : ℝ)=1
   · rw [ht1,sub_self,zero_smul,zero_add,one_smul] at h0
     have:=congrArg norm h0;simp [_ca] at this
   · by_cases ht0:(t : ℝ)=0
     · rw [ht0,sub_zero,one_smul,zero_smul,add_zero] at h0
       have:=x.1.2;rw [Metric.mem_sphere,dist_zero_right,h0,norm_zero] at this;norm_num at this
     · have h1:0 < 1 - (t : ℝ):=by linarith [t.2.2,lt_of_le_of_ne t.2.2 ht1]
       have hx:x.1.1 = -(((t : ℝ) / (1 - (t : ℝ))) • _ca d):=by
         have:=eq_neg_of_add_eq_zero_left h0
         have:=congrArg (fun v=>(1 - (t : ℝ))⁻¹ • v) this
         simpa [smul_smul,inv_mul_cancel₀ h1.ne',div_eq_inv_mul] using this
       have hnx : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       have hnn : ‖_ca d‖ = 1:=by simp [_ca]
       rw [hx,norm_neg,norm_smul,hnn,mul_one,
         Real.norm_of_nonneg (div_nonneg t.2.1 h1.le)] at hnx
       have heq:(t : ℝ)=1 - (t : ℝ):=(div_eq_one_iff_eq h1.ne').mp hnx
       rw [show (t : ℝ) / (1 - (t : ℝ))=1 from hnx,one_smul] at hx
       have hsp : -_ca d=_cg d:=by
         ext i;simp [_ca,_cg,EuclideanSpace.single_apply];split_ifs <;> ring
       exact x.2 (hx.trans hsp)
 have hns:∀ (t:unitInterval) (x:_b4 d),
     ‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d) ≠ _cg d:=by
   intro t x h0
   set v:=(1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d
   have hvn:0 < ‖v‖ := norm_pos_iff.mpr (hne t x)
   have hv:v = ‖v‖ • _cg d:=by
     have:=congrArg (fun w => ‖v‖ • w) h0
     simpa [smul_smul,mul_inv_cancel₀ hvn.ne'] using this
   by_cases ht1:(t : ℝ)=1
   · have:_ca d = ‖v‖ • _cg d:=by simpa [v,ht1] using hv
     have hc:=congrArg (fun w:EuclideanSpace ℝ (Fin (d+2))=>w (Fin.last (d+1))) this
     simp [_ca,_cg] at hc;linarith
   · have h1:0 < 1 - (t : ℝ):=lt_of_le_of_ne (by linarith [t.2.2]) (fun h=>ht1 (by linarith))
     have hsp:_ca d = -_cg d:=by
       ext i;simp [_ca,_cg,EuclideanSpace.single_apply];split_ifs <;> ring
     have hx:(1 - (t : ℝ)) • x.1.1=(‖v‖ + (t : ℝ)) • _cg d:=by
       change (1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d = ‖v‖ • _cg d at hv
       rw [hsp,smul_neg] at hv
       calc (1 - (t : ℝ)) • x.1.1 = ‖v‖ • _cg d+(t : ℝ) • _cg d :=
             eq_add_of_sub_eq hv
         _=(‖v‖ + (t : ℝ)) • _cg d:=(add_smul _ _ _).symm
     have hnx : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
     have hns1 : ‖_cg d‖ = 1:=by simp [_cg]
     have hnrm:=congrArg norm hx
     rw [norm_smul,norm_smul,hnx,hns1,mul_one,mul_one,
         Real.norm_of_nonneg h1.le,Real.norm_of_nonneg (by linarith [hvn,t.2.1])] at hnrm
     have hx':x.1.1=_cg d:=by
       rw [← hnrm] at hx
       exact smul_right_injective _ h1.ne' hx
     exact x.2 hx'
 let invT (t:unitInterval):unitInterval :=
   ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩
 have hne':∀ (t:unitInterval) (x:_b4 d),(t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d ≠ 0:=by
   intro t x
   have:=hne (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 have hns':∀ (t:unitInterval) (x:_b4 d),
     ‖(t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d‖⁻¹ •
       ((t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d) ≠ _cg d:=by
   intro t x
   have:=hns (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 refine ⟨⟨{
   toFun:=ContinuousMap.const _ ()
   invFun:=ContinuousMap.const _ np
   left_inv := ⟨{
     toFun:=fun tx =>
       ⟨⟨‖(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d‖⁻¹ •
           ((tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d),by
         rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne' tx.1 tx.2))⟩,
         hns' tx.1 tx.2⟩
     continuous_toFun:=by
       have hc:Continuous fun tx:unitInterval × _b4 d =>
           (tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
       exact ((hc.norm.inv₀ fun tx=>norm_ne_zero_iff.mpr (hne' tx.1 tx.2)).smul hc).subtype_mk _
         |>.subtype_mk _
     map_zero_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hn1 : ‖_ca d‖ = 1:=by simp [_ca]
       simp [hn1,np]
     map_one_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hx1 : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       simp [hx1] }⟩
   right_inv:=ContinuousMap.Homotopic.refl _ }⟩⟩
lemma _F (d : ℕ):ContractibleSpace (_b3 d):=by
 have:=_G d
 let e:_b4 d ≃ₜ _b3 d :=
   { toFun := fun x => ⟨⟨-x.1.1, by simp [Metric.mem_sphere.mp x.1.2]⟩, fun h => by
       apply x.2
       have hsp : -_ca d=_cg d:=by
         ext i;simp [_ca,_cg];split_ifs <;> ring
       calc x.1.1 = -(-x.1.1):=(neg_neg _).symm
         _ = -_ca d:=congrArg Neg.neg h
         _=_cg d:=hsp⟩
     invFun:=fun x=>⟨⟨-x.1.1,by simp [Metric.mem_sphere.mp x.1.2]⟩,fun h=>by
       apply x.2
       have hnp : -_cg d=_ca d:=by
         ext i;simp [_ca,_cg];split_ifs <;> ring
       calc x.1.1 = -(-x.1.1):=(neg_neg _).symm
         _ = -_cg d:=congrArg Neg.neg h
         _=_ca d:=hnp⟩
     left_inv:=fun x=>by ext;simp
     right_inv:=fun x=>by ext;simp
     continuous_toFun:=((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk
       (fun x=>by simp [Metric.mem_sphere.mp x.1.2])).subtype_mk _
     continuous_invFun:=((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk
       (fun x=>by simp [Metric.mem_sphere.mp x.1.2])).subtype_mk _ }
 exact e.contractibleSpace_iff.mp this
noncomputable def _bi (d : ℕ) :
   ContinuousMap.HomotopyEquiv (_b4 d ∩ _b3 d:Set (_cH (d+1))) (_cH d):=by
 let drop (v:EuclideanSpace ℝ (Fin (d+2))):EuclideanSpace ℝ (Fin (d+1)) :=
   (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm (fun i=>v i.castSucc)
 let lift (u:EuclideanSpace ℝ (Fin (d+1))):EuclideanSpace ℝ (Fin (d+2)) :=
   (EuclideanSpace.equiv (Fin (d+2)) ℝ).symm (Fin.snoc u 0)
 have hdrop_ne:∀ x:(_b4 d ∩ _b3 d:Set (_cH (d+1))),drop x.1.1 ≠ 0:=by
   intro x h0
   have hall:∀ i:Fin (d+1),x.1.1 i.castSucc=0:=fun i =>
     congrArg (fun v:EuclideanSpace ℝ (Fin (d+1))=>v i) h0
   have hnorm : ‖x.1.1‖ ^ 2=(x.1.1 (Fin.last (d+1))) ^ 2:=by
     rw [EuclideanSpace.norm_sq_eq]
     trans ‖x.1.1 (Fin.last (d+1))‖ ^ 2
     · refine Finset.sum_eq_single (Fin.last (d+1)) (fun i _ hi => ?_)
         (fun h=>absurd (Finset.mem_univ _) h)
       have:i=(⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h=>hi (Fin.ext h))⟩:Fin (d+1)).castSucc:=rfl
       rw [this,hall];simp
     · rw [Real.norm_eq_abs,sq_abs]
   have hx1 : ‖x.1.1‖ = 1:=by simp [Metric.mem_sphere.mp x.1.2]
   rw [hx1,one_pow] at hnorm
   rcases sq_eq_one_iff.mp hnorm.symm with hpos | hneg
   · exact x.2.2 (by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [_ca,hpos]
       · intro j;simp [_ca,Fin.castSucc_ne_last,hall j])
   · exact x.2.1 (by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [_cg,hneg]
       · intro j;simp [_cg,Fin.castSucc_ne_last,hall j])
 have hlift_drop:∀ x,(lift (drop x)) (Fin.last (d+1))=0:=by
   intro x;simp [lift]
 have hlift_mem:∀ u:_cH d,lift u.1 ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin (d+2))) 1 ∧
     lift u.1 ≠ _cg d ∧ lift u.1 ≠ _ca d:=by
   intro u
   refine ⟨?_,?_,?_⟩
   · rw [Metric.mem_sphere,dist_zero_right]
     have hsq : ‖lift u.1‖ ^ 2 = ‖u.1‖ ^ 2:=by
       rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc]
       simp [lift,Fin.snoc_castSucc,Fin.snoc_last]
     have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
     rw [hu1,one_pow] at hsq
     nlinarith [norm_nonneg (lift u.1)]
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
     simp [lift,_cg] at this
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
     simp [lift,_ca] at this
 have hdrop_cont:Continuous drop :=
   (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
     (continuous_pi fun i=>(EuclideanSpace.proj i.castSucc).continuous)
 have hlift_cont:Continuous lift :=
   (EuclideanSpace.equiv (Fin (d+2)) ℝ).symm.continuous.comp
     (continuous_pi fun i=>Fin.lastCases (by simp [Fin.snoc_last];exact continuous_const)
       (fun j=>by simp [Fin.snoc_castSucc];exact (EuclideanSpace.proj j).continuous) i)
 have hdrop_norm_pos:∀ x:(_b4 d ∩ _b3 d:Set (_cH (d+1))),
     0 < ‖drop x.1.1‖ := fun x=>norm_pos_iff.mpr (hdrop_ne x)
 let r:C((_b4 d ∩ _b3 d:Set (_cH (d+1))),_cH d) :=
   ⟨fun x=>⟨‖drop x.1.1‖⁻¹ • drop x.1.1,by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
     exact inv_mul_cancel₀ (hdrop_norm_pos x).ne'⟩,
     (((hdrop_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).norm.inv₀
       (fun x=>(hdrop_norm_pos x).ne')).smul
       (hdrop_cont.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
       (fun x=>by
         rw [Metric.mem_sphere,dist_zero_right]
         change ‖‖drop x.1.1‖⁻¹ • drop x.1.1‖ = 1
         rw [norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (hdrop_norm_pos x).ne')⟩
 let j:C(_cH d,(_b4 d ∩ _b3 d:Set (_cH (d+1)))) :=
   ⟨fun u=>⟨⟨lift u.1,(hlift_mem u).1⟩,(hlift_mem u).2.1,(hlift_mem u).2.2⟩,
     (hlift_cont.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _⟩
 have hpath_ne:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     (1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1) ≠ 0:=by
   intro t x h0
   have hlast:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h0
   have hdrop_eq:∀ i:Fin (d+1),
       ((1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹) * x.1.1 i.castSucc=0:=by
     intro i
     have hc:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v i.castSucc) h0
     have hl:lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc = ‖drop x.1.1‖⁻¹ * x.1.1 i.castSucc:=by
       simp [lift,drop,Fin.snoc_castSucc]
     simpa [hl,add_mul,mul_assoc] using hc
   have hpos_coeff:0 < (1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹ := by
     by_cases ht:(t : ℝ)=0
     · simp [ht]
     · have:0 < (t : ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht)
       have h1:0 ≤ 1 - (t : ℝ):=by linarith [t.2.2]
       have h2:0 < (t : ℝ) * ‖drop x.1.1‖⁻¹ := mul_pos this (inv_pos.mpr (hdrop_norm_pos x))
       linarith
   apply hdrop_ne x
   ext i;exact (mul_eq_zero.mp (hdrop_eq i)).resolve_left hpos_coeff.ne'
 have hpath_drop_ne:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     drop (‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))) ≠ 0:=by
   intro t x h0
   set v:=(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)
   have hvn:0 < ‖v‖ := norm_pos_iff.mpr (hpath_ne t x)
   have hpos_coeff:0 < (1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹ := by
     by_cases ht:(t : ℝ)=0
     · simp [ht]
     · have:0 < (t : ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht)
       have h1:0 ≤ 1 - (t : ℝ):=by linarith [t.2.2]
       linarith [mul_pos this (inv_pos.mpr (hdrop_norm_pos x))]
   apply hdrop_ne x;ext i
   have hc:=congrArg (fun w:EuclideanSpace ℝ (Fin (d+1))=>w i) h0
   have hl:lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc = ‖drop x.1.1‖⁻¹ * x.1.1 i.castSucc:=by
     simp [lift,drop,Fin.snoc_castSucc]
   have hc' : ‖v‖⁻¹ * (((1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹) * x.1.1 i.castSucc)=0:=by
     have hc1 : ‖v‖⁻¹ * ((1 - (t : ℝ)) * x.1.1 i.castSucc +
         (t : ℝ) * lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc)=0:=hc
     rw [hl] at hc1
     linarith [hc1]
   exact ((mul_eq_zero.mp hc').resolve_left (inv_ne_zero hvn.ne') |> mul_eq_zero.mp).resolve_left hpos_coeff.ne'
 have hnot_poles:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     let w := ‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))
     w ≠ _cg d ∧ w ≠ _ca d:=by
   intro t x
   constructor
   · intro h;apply hpath_drop_ne t x;rw [h];ext i;simp [drop,_cg,Fin.castSucc_ne_last]
   · intro h;apply hpath_drop_ne t x;rw [h];ext i;simp [drop,_ca,Fin.castSucc_ne_last]
 let invT (t:unitInterval):unitInterval :=
   ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩
 have hpath_ne':∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     (t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1) ≠ 0:=by
   intro t x
   have:=hpath_ne (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 have hnot_poles':∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     let w := ‖(t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))
     w ≠ _cg d ∧ w ≠ _ca d:=by
   intro t x
   have:=hnot_poles (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 exact {
   toFun:=r
   invFun:=j
   left_inv := ⟨{
     toFun:=fun tx =>
       let v:=(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • lift (‖drop tx.2.1.1‖⁻¹ • drop tx.2.1.1)
       ⟨⟨‖v‖⁻¹ • v,by
         rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpath_ne' tx.1 tx.2))⟩,
         hnot_poles' tx.1 tx.2⟩
     continuous_toFun:=by
       let vfun:unitInterval × (_b4 d ∩ _b3 d:Set (_cH (d+1))) →
           EuclideanSpace ℝ (Fin (d+2)) :=
         fun tx=>(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • lift (‖drop tx.2.1.1‖⁻¹ • drop tx.2.1.1)
       have hvc:Continuous vfun :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
             (hlift_cont.comp (continuous_subtype_val.comp (r.continuous.comp continuous_snd))))
       exact ((hvc.norm.inv₀ fun tx=>norm_ne_zero_iff.mpr (hpath_ne' tx.1 tx.2)).smul hvc).subtype_mk _
         |>.subtype_mk _
     map_zero_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hl1 : ‖lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖ = 1:=by
         have h:=(hlift_mem (r x)).1
         rw [Metric.mem_sphere,dist_zero_right] at h
         exact h
       simp [j,r,hl1]
     map_one_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hx1 : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       simp [hx1] }⟩
   right_inv:=by
     have:r.comp j=ContinuousMap.id _:=by
       ext u i
       have hdl:drop (lift u.1)=u.1:=by ext k;simp [drop,lift,Fin.snoc_castSucc]
       have hu1 : ‖u.1‖ = 1:=by simp [Metric.mem_sphere.mp u.2]
       simp [r,j,hdl,hu1]
     exact this ▸ ContinuousMap.Homotopic.refl _ }
section LocalHomologyThm
lemma _k {R : Type} [CommRing R] {C D : Cpx R}
   (φ : Cpx.Hom C D) (hbij:∀ p,Function.Bijective (φ.f p)) (n : ℕ) :
   Function.Bijective (φ.mapH n):=by
 constructor
 · intro a b hab
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH] at hab
   rw [Cpx.mkH_eq_mkH_iff] at hab ⊢
   rcases hab with ⟨w,hw⟩
   rcases (hbij (n+1)).2 w with ⟨v,hv⟩
   exact ⟨v,(hbij n).1 (by rw [φ.comm n,hv,hw,map_sub])⟩
 · intro c
   induction c using Cpx.H_ind with | h x hx =>
   rcases (hbij n).2 x with ⟨y,hy⟩
   have hyZ:y ∈ C.Z n:=by
     cases n with
     | zero=>trivial
     | succ r=>exact (hbij r).1 (by rw [φ.comm r,hy,hx,map_zero])
   exact ⟨C.mkH n y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩
lemma _aL {k : Type} [CommRing k] {A B C A' B' C' : Cpx k}
   (S:Cpx.SES A B C) (S':Cpx.SES A' B' C')
   (fA:Cpx.Hom A A') (fB:Cpx.Hom B B') (fC:Cpx.Hom C C')
   (h1:∀ p x,fB.f p (S.i.f p x)=S'.i.f p (fA.f p x))
   (h2:∀ p x,fC.f p (S.p.f p x)=S'.p.f p (fB.f p x))
   (hfA:Cpx.QuasiIso fA) (hfB:Cpx.QuasiIso fB) :
   Cpx.QuasiIso fC:=by
 intro n
 have hsqI:∀ m x,fB.mapH m (S.i.mapH m x)=S'.i.mapH m (fA.mapH m x):=fun m x=>by
   induction x using Cpx.H_ind with | h a ha =>
   simp only [Cpx.Hom.mapH_mkH];congr 1;exact h1 m a
 have hsqP:∀ m x,fC.mapH m (S.p.mapH m x)=S'.p.mapH m (fB.mapH m x):=fun m x=>by
   induction x using Cpx.H_ind with | h b hb =>
   simp only [Cpx.Hom.mapH_mkH];congr 1;exact h2 m b
 have hsqD:∀ m x,fA.mapH m (S.delta m x)=S'.delta m (fC.mapH (m+1) x):=fun m x =>
   _lCF (S.delta_nat S' fA fB fC h1 h2 m) x
 cases n with
 | zero =>
   constructor
   · intro x y hxy
     suffices h:∀ z,fC.mapH 0 z=0 → z=0 from sub_eq_zero.mp (h (x - y) (by rw [map_sub,hxy,sub_self]))
     intro z hz
     rcases S.p_mapH_zero_surj z with ⟨b,rfl⟩
     have hb':fB.mapH 0 b ∈ LinearMap.ker (S'.p.mapH 0):=by
       rw [LinearMap.mem_ker,← hsqP 0];exact hz
     rw [← S'.exact_B 0] at hb'
     rcases hb' with ⟨a',ha'⟩
     rcases (hfA 0).2 a' with ⟨a,rfl⟩
     have hba:S.i.mapH 0 a=b:=(hfB 0).1 (by rw [hsqI 0];exact ha')
     rw [← hba]
     have:S.i.mapH 0 a ∈ LinearMap.ker (S.p.mapH 0):=by rw [← S.exact_B 0];exact ⟨a,rfl⟩
     exact this
   · intro y
     rcases S'.p_mapH_zero_surj y with ⟨b',rfl⟩
     rcases (hfB 0).2 b' with ⟨b,rfl⟩
     exact ⟨S.p.mapH 0 b,hsqP 0 b⟩
 | succ m =>
   constructor
   · intro x y hxy
     suffices h:∀ z,fC.mapH (m+1) z=0 → z=0 from sub_eq_zero.mp (h (x - y) (by rw [map_sub,hxy,sub_self]))
     intro z hz
     have h4:fA.mapH m (S.delta m z)=0:=by rw [hsqD m,hz,map_zero]
     have hd0:S.delta m z=0:=(hfA m).1 (by rw [h4,map_zero])
     have hz':z ∈ LinearMap.range (S.p.mapH (m+1)):=by rw [S.exact_C m];exact hd0
     rcases hz' with ⟨b,rfl⟩
     have h2:fB.mapH (m+1) b ∈ LinearMap.ker (S'.p.mapH (m+1)):=by
       rw [LinearMap.mem_ker,← hsqP (m+1)];exact hz
     rw [← S'.exact_B (m+1)] at h2
     rcases h2 with ⟨a',ha'⟩
     rcases (hfA (m+1)).2 a' with ⟨a,rfl⟩
     have hba:S.i.mapH (m+1) a=b:=(hfB (m+1)).1 (by rw [hsqI (m+1)];exact ha')
     rw [← hba]
     have:S.i.mapH (m+1) a ∈ LinearMap.ker (S.p.mapH (m+1)):=by rw [← S.exact_B (m+1)];exact ⟨a,rfl⟩
     exact this
   · intro y
     have hy4:S'.delta m y ∈ LinearMap.ker (S'.i.mapH m):=by
       rw [← S'.exact_A m];exact ⟨y,rfl⟩
     rcases (hfA m).2 (S'.delta m y) with ⟨x4,hx4⟩
     have hx4k:S.i.mapH m x4=0:=(hfB m).1 (by rw [hsqI m,hx4,map_zero];exact hy4)
     have hx4r:x4 ∈ LinearMap.range (S.delta m):=by rw [S.exact_A m];exact hx4k
     rcases hx4r with ⟨x3,rfl⟩
     have hdiff:y - fC.mapH (m+1) x3 ∈ LinearMap.ker (S'.delta m):=by
       rw [LinearMap.mem_ker,map_sub,← hsqD m,hx4,sub_self]
     rw [← S'.exact_C m] at hdiff
     rcases hdiff with ⟨z2,hz2⟩
     rcases (hfB (m+1)).2 z2 with ⟨x2,rfl⟩
     refine ⟨x3+S.p.mapH (m+1) x2,?_⟩
     rw [map_add,hsqP (m+1),hz2,add_sub_cancel]
lemma _g (e : ℕ):PathConnectedSpace (_cH (e+1)):=by
 haveI:=_G e
 haveI:=_F e
 have h1:IsPathConnected (_b4 e):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
 have h2:IsPathConnected (_b3 e):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
 have hne_i:(_b4 e ∩ _b3 e).Nonempty:=by
   let w:EuclideanSpace ℝ (Fin (e+2)):=EuclideanSpace.single ⟨0,by omega⟩ 1
   refine ⟨⟨w,by simp [w]⟩,?_,?_⟩
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) h
     simp [w,_cg,show (⟨0,by omega⟩:Fin (e+2)) ≠ Fin.last (e+1) by
       intro he;have:=congrArg Fin.val he;simp at this] at this
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) h
     simp [w,_ca,show (⟨0,by omega⟩:Fin (e+2)) ≠ Fin.last (e+1) by
       intro he;have:=congrArg Fin.val he;simp at this] at this
 have hunion:_b4 e ∪ _b3 e=Set.univ:=by
   ext x;constructor
   · intro _;trivial
   · intro _;by_cases h:x.1=_cg e
     · right;intro hn
       have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) (h.symm.trans hn)
       simp [_cg,_ca] at this;norm_num at this
     · left;exact h
 have hpc:IsPathConnected (Set.univ:Set (_cH (e+1))):=by
   rw [← hunion];exact h1.union h2 hne_i
 exact { nonempty := ⟨⟨_ca e, by simp [_ca]⟩⟩
         joined:=fun x y=>by
           rcases hpc.joinedIn x trivial y trivial with ⟨γ,_⟩;exact ⟨γ⟩ }
lemma _r (e : ℕ):ConnectedSpace (_cH (e+1)) :=
 haveI:=_g e;inferInstance
lemma _p (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (i : ℕ):Function.Bijective ((_bG R W).mapH i) :=
 _k (_bG R W) (_Q R W) i
lemma _bL (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
   (f:C(X,Y)) (c:Sing 0 X →₀ R):aug R Y ((SingCpx.map R f).f 0 c)=aug R X c:=by
 have:(aug R Y).comp ((SingCpx.map R f).f 0)=aug R X:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
   simp [aug,SingCpx.map,Finsupp.lmapDomain_apply]
 exact _lCF this c
lemma _aB (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (c:Sing 0 W →₀ R) :
   aug R W c=aug R X ((_bG R W).f 0 c).1 :=
 (_bL R (_bR W) c).symm
lemma _S (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (c:(_bI R W).toCpx.obj 0) :
   aug R W ((LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)).symm c) =
   aug R X c.1:=by
 let e:=LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)
 rw [_aB R W (e.symm c)]
 have h:(_bG R W).f 0 (e.symm c)=c:=e.apply_symm_apply c
 rw [h]
lemma _J (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (x:(_bI R W).toCpx.obj 0) (hx:x ∈ (_bI R W).toCpx.Z 0) :
   _cZ R W ((LinearEquiv.ofBijective ((_bG R W).mapH 0)
     (_p R W 0)).symm ((_bI R W).toCpx.mkH 0 x hx))=aug R X x.1:=by
 let e:=LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)
 have h1:(_bG R W).mapH 0 ((SingCpx R W).mkH 0 (e.symm x) trivial) =
     (_bI R W).toCpx.mkH 0 x hx :=
   congrArg (fun z=>(_bI R W).toCpx.mkH 0 z trivial) (e.apply_symm_apply x)
 have h2:(LinearEquiv.ofBijective ((_bG R W).mapH 0)
     (_p R W 0)).symm ((_bI R W).toCpx.mkH 0 x hx) =
     (SingCpx R W).mkH 0 (e.symm x) trivial:=by
   apply (LinearEquiv.ofBijective _ (_p R W 0)).injective
   exact (LinearEquiv.apply_symm_apply _ _).trans h1.symm
 exact (congrArg (_cZ R W) h2).trans ((_ci R W _ trivial).trans (_S R W x))
noncomputable def _a3 (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (x₀ : EuclideanSpace ℝ (Fin (d+1))) (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) :
   C(_cH d,(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))) :=
 ⟨fun u=>⟨x₀ + R • u.1,fun hmem=>by
   have hlt:=Metric.mem_ball.mp (hKR hmem)
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le] at hlt
   have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
   rw [hu1,mul_one] at hlt;exact lt_irrefl R hlt⟩,
   Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.const_smul R)) _⟩
noncomputable def _ap (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (_hKc:IsCompact K) (hKconv:Convex ℝ K) (x₀ : EuclideanSpace ℝ (Fin (d+1))) (hx₀ : x₀ ∈ K)
   (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) :
   ContinuousMap.HomotopyEquiv (Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))) (_cH d):=by
 have hne:∀ y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),y.1 - x₀ ≠ 0:=by
   intro y h0;exact y.2 (sub_eq_zero.mp h0 ▸ hx₀)
 have hnp:∀ y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),0 < ‖y.1 - x₀‖ :=
   fun y=>norm_pos_iff.mpr (hne y)
 let r:C((Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),_cH d) :=
   ⟨fun y=>⟨‖y.1 - x₀‖⁻¹ • (y.1 - x₀),by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
     exact inv_mul_cancel₀ (hnp y).ne'⟩,
     (((continuous_subtype_val.sub continuous_const).norm.inv₀ (fun y=>(hnp y).ne')).smul
       (continuous_subtype_val.sub continuous_const)).subtype_mk
       (fun y=>by
         rw [Metric.mem_sphere,dist_zero_right]
         change ‖‖y.1 - x₀‖⁻¹ • (y.1 - x₀)‖ = 1
         rw [norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (hnp y).ne')⟩
 let j:=_a3 d K x₀ R hR hKR
 have hmem_compl:∀ (t:unitInterval) (y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))),
     x₀ + ((t : ℝ)+(1 - (t : ℝ)) * (R / ‖y.1 - x₀‖)) • (y.1 - x₀) ∈ Kᶜ := by
   intro t y hmem
   set s:=(t : ℝ)+(1 - (t : ℝ)) * (R / ‖y.1 - x₀‖)
   by_cases hge:R ≤ ‖y.1 - x₀‖
   · have hlt:=Metric.mem_ball.mp (hKR hmem)
     rw [dist_eq_norm,add_sub_cancel_left,norm_smul] at hlt
     have hs_pos:0 ≤ s:=by
       dsimp [s];have:=t.2.1;have:=t.2.2;positivity
     rw [Real.norm_of_nonneg hs_pos] at hlt
     have hs_mul:s * ‖y.1 - x₀‖ = (t : ℝ) * ‖y.1 - x₀‖ + (1 - (t : ℝ)) * R:=by
       dsimp [s];rw [add_mul,mul_assoc,div_mul_cancel₀ _ (hnp y).ne']
     rw [hs_mul] at hlt
     nlinarith [t.2.1,t.2.2]
   · push Not at hge
     have hs_ge1:1 ≤ s:=by
       dsimp [s]
       have hratio:1 < R / ‖y.1 - x₀‖ := (one_lt_div (hnp y)).mpr hge
       nlinarith [t.2.1,t.2.2]
     have hs_pos:0 < s:=lt_of_lt_of_le zero_lt_one hs_ge1
     have hinv_le1:s⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hs_ge1
     have hcomb:(1 - s⁻¹) • x₀ + s⁻¹ • (x₀ + s • (y.1 - x₀)) ∈ K :=
       hKconv hx₀ hmem (by linarith) (inv_nonneg.mpr hs_pos.le) (by ring)
     have heq:(1 - s⁻¹) • x₀ + s⁻¹ • (x₀ + s • (y.1 - x₀))=y.1:=by
       rw [smul_add,smul_smul,inv_mul_cancel₀ hs_pos.ne',one_smul,
           ← add_assoc,← add_smul,sub_add_cancel,one_smul,add_sub_cancel]
     exact y.2 (heq ▸ hcomb)
 exact {
   toFun:=r
   invFun:=j
   left_inv := ⟨{
     toFun:=fun ty =>
       ⟨x₀ + ((ty.1 : ℝ)+(1 - (ty.1 : ℝ)) * (R / ‖ty.2.1 - x₀‖)) • (ty.2.1 - x₀),
        hmem_compl ty.1 ty.2⟩
     continuous_toFun :=
       (continuous_const.add
         (((continuous_subtype_val.comp continuous_fst).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (continuous_const.div
               ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
               (fun ty=>(hnp ty.2).ne')))).smul
           ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).subtype_mk _
     map_zero_left:=fun y=>Subtype.ext (by
       simp [j,_a3,r,div_eq_mul_inv,smul_smul])
     map_one_left:=fun y=>Subtype.ext (by simp) }⟩
   right_inv:=by
     have:r.comp j=ContinuousMap.id _:=by
       ext u i
       change (‖(x₀ + R • u.1) - x₀‖⁻¹ • ((x₀ + R • u.1) - x₀)) i=u.1 i
       have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
       rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu1,mul_one,
           smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
     exact this ▸ ContinuousMap.Homotopic.refl _ }
lemma _l (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (hKc:IsCompact K) (hKconv:Convex ℝ K) (x₀ : EuclideanSpace ℝ (Fin (d+1))) (hx₀ : x₀ ∈ K)
   (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) (u:_cH d) :
   ((_ap d K hKc hKconv x₀ hx₀ R hR hKR).invFun u).1=x₀ + R • u.1:=rfl
lemma _j (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) :
   let 𝒰 : Bool → Set X:=fun b=>if b then A else B
   let f:Cpx.Hom (_bQ R 𝒰).toCpx (_bI R (A ∪ B)).toCpx :=
     { f := fun p =>
         { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => by
             rcases hc σ hσ with ⟨b,hb⟩
             cases b
             · exact le_trans hb _sUR
             · exact le_trans hb _sUL⟩
           map_add':=fun _ _=>rfl
           map_smul':=fun _ _=>rfl }
       comm:=fun _ _=>rfl }
   Cpx.QuasiIso f:=by
 intro 𝒰 f m
 let 𝒱 : Bool → Set (A ∪ B:Set X):=fun b =>
   if b then {x | (x : X) ∈ A} else {x | (x : X) ∈ B}
 have hopen:∀ b,IsOpen (𝒱 b):=fun b=>by
   cases b
   · exact hB.preimage continuous_subtype_val
   · exact hA.preimage continuous_subtype_val
 have hcov:∀ x:(A ∪ B:Set X),∃ b,x ∈ 𝒱 b:=fun x=>by
   rcases x.2 with hx | hx
   · exact ⟨true,hx⟩
   · exact ⟨false,hx⟩
 have hq:Cpx.QuasiIso (_bQ R 𝒱).incl :=
   _4 R 𝒱 hopen hcov
 let e1:Cpx.Hom (_bQ R 𝒱).toCpx (_bQ R 𝒰).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ =>
           ⟨Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) c,fun τ hτ => by
             classical
             have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR (A ∪ B))) c).support :=
               Finsupp.mem_support_iff.mpr hτ
             rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
             rcases hc σ (_fMS hσ) with ⟨b,hb⟩
             refine ⟨b,?_⟩
             rintro _ ⟨t,rfl⟩
             cases b <;> exact hb ⟨t,rfl⟩⟩
         map_add':=fun x y=>Subtype.ext (map_add _ x.1 y.1)
         map_smul':=fun r x=>Subtype.ext (map_smul _ r x.1) }
     comm:=fun p x=>Subtype.ext ((SingCpx.map R (_bR (A ∪ B))).comm p x.1) }
 have he1_bij:∀ p,Function.Bijective (e1.f p):=fun p=>by
   classical
   have hinj:Function.Injective (Sing.map (_bR (A ∪ B)) (p:=p)):=fun s1 s2 hs=>by
     ext t;exact congrArg (fun g:Sing p X=>g t) hs
   constructor
   · intro x y h
     have hv:Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) (x.1 - y.1)=0:=by
       rw [map_sub];exact sub_eq_zero.mpr (congrArg Subtype.val h)
     refine Subtype.ext (sub_eq_zero.mp (by
       ext σ;have:=congrArg (fun f:Sing p X →₀ R=>f (Sing.map (_bR (A ∪ B)) σ)) hv
       simpa [Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj] using this))
   · intro ⟨c,hc⟩
     have hc':c ∈ _ch R (A ∪ B) p:=fun σ hσ => by
       rcases hc σ hσ with ⟨b,hb⟩
       cases b
       · exact le_trans hb _sUR
       · exact le_trans hb _sUL
     rcases (_Q R (A ∪ B) p).2 ⟨c,hc'⟩ with ⟨c',hc'_eq⟩
     have hc'_val:Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) c'=c :=
       congrArg Subtype.val hc'_eq
     have hc'_small:c' ∈ _cq R 𝒱 p:=fun σ hσ => by
       have hmem:c (Sing.map (_bR (A ∪ B)) σ) ≠ 0:=by
         rw [← hc'_val,Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj];exact hσ
       rcases hc _ hmem with ⟨b,hb⟩
       exact ⟨b,by rintro _ ⟨t,rfl⟩;cases b <;> exact hb ⟨t,rfl⟩⟩
     exact ⟨⟨c',hc'_small⟩,Subtype.ext hc'_val⟩
 have he1_q:Cpx.QuasiIso e1:=_k e1 he1_bij
 have hcomp_eq:Cpx.Hom.comp f e1=Cpx.Hom.comp (_bG R (A ∪ B)) (_bQ R 𝒱).incl:=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;rfl
 have hcomp_q:Cpx.QuasiIso (Cpx.Hom.comp f e1):=by
   rw [hcomp_eq];intro n
   rw [Cpx.Hom.mapH_comp]
   exact (_p R (A ∪ B) n).comp (hq n)
 have hfe1:Function.Bijective (f.mapH m ∘ e1.mapH m):=by
   change Function.Bijective ((f.mapH m).comp (e1.mapH m))
   rw [← Cpx.Hom.mapH_comp];exact hcomp_q m
 exact ⟨fun a b hab=>by
     rcases (he1_q m).2 a with ⟨a',rfl⟩
     rcases (he1_q m).2 b with ⟨b',rfl⟩
     exact congrArg (e1.mapH m) (hfe1.1 hab),
   fun c=>let ⟨x,hx⟩:=hfe1.2 c;⟨e1.mapH m x,hx⟩⟩
noncomputable def _aY (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx.Hom (_aX R A B) (RelCpx R X (A ∪ B)) where
 f p:=Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => by
   rcases hc σ hσ with ⟨b,hb⟩
   cases b
   · exact le_trans hb _sUR
   · exact le_trans hb _sUL)
 comm p x:=by refine Quotient.inductionOn' x fun _=>rfl
lemma _D (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) :
   Cpx.QuasiIso (_aY R A B):=by
 let 𝒰 : Bool → Set X:=fun b=>if b then A else B
 let f:Cpx.Hom (_bQ R 𝒰).toCpx (_bI R (A ∪ B)).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => by
           rcases hc σ hσ with ⟨b,hb⟩
           cases b
           · exact le_trans hb _sUR
           · exact le_trans hb _sUL⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 exact _aL (_bQ R 𝒰).ses (_bI R (A ∪ B)).ses
   f (Cpx.Hom.id _) (_aY R A B)
   (fun _ _=>rfl)
   (fun _ _=>rfl)
   (_j R A B hA hB)
   (fun n=>by rw [Cpx.Hom.mapH_id];exact Function.bijective_id)
lemma _f {k : Type} [Field k] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) (i : ℕ)
   [Subsingleton (RelH k i X A)] [Subsingleton (RelH k i X B)]
   [Subsingleton (RelH k (i+1) X (A ∪ B))] :
   Subsingleton (RelH k i X (A ∩ B)):=by
 let S:=_b1 k A B
 have hC:Subsingleton ((_aX k A B).H (i+1)) :=
   (LinearEquiv.ofBijective _ (_D k A B hA hB (i+1))).toEquiv.subsingleton_congr.mpr
     inferInstance
 have hB_sub:Subsingleton ((_b0 k A B).H i):=by
   refine subsingleton_iff.mpr fun a b => ?_
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   have hx1:x.1 ∈ (RelCpx k X A).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hx]
   have hx2:x.2 ∈ (RelCpx k X B).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hx]
   have hy1:y.1 ∈ (RelCpx k X A).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hy]
   have hy2:y.2 ∈ (RelCpx k X B).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hy]
   have h1:(RelCpx k X A).mkH i x.1 hx1=(RelCpx k X A).mkH i y.1 hy1:=Subsingleton.elim _ _
   have h2:(RelCpx k X B).mkH i x.2 hx2=(RelCpx k X B).mkH i y.2 hy2:=Subsingleton.elim _ _
   have h1':x.1 - y.1 ∈ (RelCpx k X A).B i:=(Cpx.mkH_eq_mkH_iff (RelCpx k X A) i x.1 y.1 hx1 hy1).mp h1
   have h2':x.2 - y.2 ∈ (RelCpx k X B).B i:=(Cpx.mkH_eq_mkH_iff (RelCpx k X B) i x.2 y.2 hx2 hy2).mp h2
   rw [Cpx.mkH_eq_mkH_iff]
   rcases h1' with ⟨w1,hw1⟩;rcases h2' with ⟨w2,hw2⟩
   exact ⟨(w1,w2),Prod.ext hw1 hw2⟩
 exact Cpx.subsingleton_of_exact (S.delta i) (S.i.mapH i) (S.exact_A i)
noncomputable def _cp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   {A B : Set X} (hAB : A ⊆ B) (i : ℕ) : RelH R i X A →ₗ[R] RelH R i X B :=
 (show Cpx.Hom (RelCpx R X A) (RelCpx R X B) from
   { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => le_trans (hc σ hσ) hAB)
     comm:=fun _ x=>by refine Quotient.inductionOn' x fun _=>rfl }).mapH i
lemma _bp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (i : ℕ) :
   (_cp R hBC i).comp (_cp R hAB i)=_cp R (le_trans hAB hBC) i:=by
 dsimp [_cp];rw [← Cpx.Hom.mapH_comp];congr 1;apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x
 refine Quotient.inductionOn' x fun _=>rfl
lemma _5 (k:Type) [Field k] :
   Nonempty (SingH k 0 (_cH 0) ≃ₗ[k] (k × k)) ∧
   ∀ i : ℕ,0 < i → Subsingleton (SingH k i (_cH 0)):=by
 let pPos:_cH 0:=⟨EuclideanSpace.single 0 1,by simp⟩
 let pNeg:_cH 0:=⟨EuclideanSpace.single 0 (-1),by simp⟩
 have hdisj:∀ (x:_cH 0),x=pPos ∨ x=pNeg:=by
   intro x
   have hx1 : ‖x.1‖ = 1:=by simpa [Metric.mem_sphere] using x.2
   have hsq:(x.1 0) ^ 2=1:=by
     have:=congrArg (· ^ 2) hx1
     rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one,one_pow] at this
     simpa using this
   rcases sq_eq_one_iff.mp hsq with h | h
   · left;ext j;fin_cases j;simp [pPos,h]
   · right;ext j;fin_cases j;simp [pNeg,h]
 have hne:pPos ≠ pNeg:=by
   intro h;have:=congrArg (fun x:_cH 0=>x.1 0) h;simp [pPos,pNeg] at this;norm_num at this
 have hconst:∀ (p : ℕ) (σ : Sing p (_cH 0)),
     σ = ContinuousMap.const _ pPos ∨ σ = ContinuousMap.const _ pNeg:=by
   intro p σ
   let t0:_cW p:=⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
   have hconn:IsPreconnected (Set.range σ):=by
     rw [← Set.image_univ];exact isPreconnected_univ.image σ σ.continuous.continuousOn
   have hEq:∀ t,σ t = σ t0:=fun t=>by
     by_contra hne_t
     have hU : IsOpen {x : _cH 0 | 0 < x.1 0} :=
       isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)
     have hV : IsOpen {x : _cH 0 | x.1 0 < 0} :=
       isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val) continuous_const
     have hcov : Set.range σ ⊆ {x : _cH 0 | 0 < x.1 0} ∪ {x : _cH 0 | x.1 0 < 0} := by
       intro x _;rcases hdisj x with rfl | rfl
       · exact Or.inl (by simp [pPos])
       · exact Or.inr (by simp [pNeg])
     rcases hdisj (σ t) with ht | ht <;> rcases hdisj (σ t0) with ht0 | ht0
     · exact hne_t (ht.trans ht0.symm)
     · rcases hconn _ _ hU hV hcov ⟨σ t,⟨t,rfl⟩,by rw [ht];simp [pPos]⟩
         ⟨σ t0,⟨t0,rfl⟩,by rw [ht0];simp [pNeg]⟩ with ⟨z,_,hz1,hz2⟩
       exact lt_irrefl (0 : ℝ) (lt_trans (Set.mem_setOf.mp hz1) (Set.mem_setOf.mp hz2))
     · rcases hconn _ _ hU hV hcov ⟨σ t0,⟨t0,rfl⟩,by rw [ht0];simp [pPos]⟩
         ⟨σ t,⟨t,rfl⟩,by rw [ht];simp [pNeg]⟩ with ⟨z,_,hz1,hz2⟩
       exact lt_irrefl (0 : ℝ) (lt_trans (Set.mem_setOf.mp hz1) (Set.mem_setOf.mp hz2))
     · exact hne_t (ht.trans ht0.symm)
   rcases hdisj (σ t0) with h | h
   · left;ext t j;exact congrArg (fun x:_cH 0=>x.1 j) ((hEq t).trans h)
   · right;ext t j;exact congrArg (fun x:_cH 0=>x.1 j) ((hEq t).trans h)
 let σPos (p : ℕ):Sing p (_cH 0):=ContinuousMap.const _ pPos
 let σNeg (p : ℕ):Sing p (_cH 0):=ContinuousMap.const _ pNeg
 have hface_pos:∀ p i,(σPos (p+1)).face i = σPos p:=fun _ _=>by ext;rfl
 have hface_neg:∀ p i,(σNeg (p+1)).face i = σNeg p:=fun _ _=>by ext;rfl
 have hd_pos:∀ p (r:k),_cU k (_cH 0) p (Finsupp.single (σPos (p+1)) r) =
     (∑ i:Fin (p+2),(-1:k) ^ i.val) • Finsupp.single (σPos p) r:=by
   intro p r
   have hsm:Finsupp.single (σPos (p+1)) r=r • Finsupp.single (σPos (p+1)) (1:k):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF]
   simp_rw [hface_pos]
   rw [← Finset.sum_smul,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hd_neg:∀ p (r:k),_cU k (_cH 0) p (Finsupp.single (σNeg (p+1)) r) =
     (∑ i:Fin (p+2),(-1:k) ^ i.val) • Finsupp.single (σNeg p) r:=by
   intro p r
   have hsm:Finsupp.single (σNeg (p+1)) r=r • Finsupp.single (σNeg (p+1)) (1:k):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF]
   simp_rw [hface_neg]
   rw [← Finset.sum_smul,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hpn:∀ p,σPos p ≠ σNeg p:=fun p h =>
   hne (congrArg (fun f:Sing p (_cH 0)=>f ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩) h)
 have hsplit:∀ p (c:Sing p (_cH 0) →₀ k),
     c=Finsupp.single (σPos p) (c (σPos p))+Finsupp.single (σNeg p) (c (σNeg p)):=by
   intro p c
   classical
   ext τ
   rcases hconst p τ with rfl | rfl
   · change c (σPos p)=Finsupp.single (σPos p) (c (σPos p)) (σPos p) +
       Finsupp.single (σNeg p) (c (σNeg p)) (σPos p)
     rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn p),add_zero]
   · change c (σNeg p)=Finsupp.single (σPos p) (c (σPos p)) (σNeg p) +
       Finsupp.single (σNeg p) (c (σNeg p)) (σNeg p)
     exact (zero_add (c (σNeg p))).symm.trans
       (congrArg₂ (· + ·) (Finsupp.single_eq_of_ne (hpn p).symm).symm Finsupp.single_eq_same.symm)
 have hsum_even:∀ m : ℕ,∑ i:Fin (2 * m+3),(-1:k) ^ i.val=1:=by
   intro m;induction m with
   | zero=>simp [Fin.sum_univ_three]
   | succ m ih =>
     rw [show 2 * (m+1)+3=(2 * m+3)+2 by omega,Fin.sum_univ_castSucc,
       Fin.sum_univ_castSucc]
     simp only [Fin.val_castSucc]
     have h1:(-1:k) ^ (Fin.last (2 * m+3)).val = -1:=by
       simp only [Fin.val_last]
       rw [show 2 * m+3=2 * (m+1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
     have h2:(-1:k) ^ (Fin.last (2 * m+4)).val=1:=by
       simp only [Fin.val_last]
       rw [show 2 * m+4=2 * (m+2) by omega,pow_mul,neg_one_sq,one_pow]
     rw [ih,h1,h2];ring
 constructor
 ·
   let eval:SingH k 0 (_cH 0) →ₗ[k] (k × k) :=
     Submodule.liftQ _
       { toFun := fun c => (c.1 (σPos 0), c.1 (σNeg 0))
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
       (by
         rintro ⟨c,_⟩ ⟨w,hw⟩
         have h0:∑ i:Fin 2,(-1:k) ^ i.val=0:=by rw [Fin.sum_univ_two];norm_num
         have hd0:_cU k (_cH 0) 0 w=0:=by
           rw [hsplit 1 w,map_add,hd_pos,hd_neg,h0,zero_smul,zero_smul,add_zero]
         have hc0:c=0:=hw.symm.trans hd0
         exact Prod.ext (by change c (σPos 0) = 0; rw [hc0]; rfl) (by change c (σNeg 0) = 0; rw [hc0]; rfl))
   refine ⟨LinearEquiv.ofBijective eval ⟨?_,?_⟩⟩
   · intro a b hab
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.mkH_eq_mkH_iff]
     have h1:x (σPos 0)=y (σPos 0):=congrArg Prod.fst hab
     have h2:x (σNeg 0)=y (σNeg 0):=congrArg Prod.snd hab
     have hxy:x=y:=by rw [hsplit 0 x,hsplit 0 y,h1,h2]
     exact ⟨0, by change _cU k (_cH 0) 0 0 = x - y; rw [map_zero, hxy, sub_self]⟩
   · rintro ⟨a,b⟩
     exact ⟨(SingCpx k (_cH 0)).mkH 0 (Finsupp.single (σPos 0) a+Finsupp.single (σNeg 0) b) trivial,
       Prod.ext
         (by change (Finsupp.single (σPos 0) a + Finsupp.single (σNeg 0) b) (σPos 0) = a
             rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn 0),add_zero])
         (by change (Finsupp.single (σPos 0) a + Finsupp.single (σNeg 0) b) (σNeg 0) = b
             rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn 0).symm,zero_add])⟩
 ·
   intro i hi;cases i with
   | zero=>omega
   | succ m =>
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.mkH_eq_mkH_iff]
     set c:Sing (m+1) (_cH 0) →₀ k:=x - y
     have hcZ:_cU k (_cH 0) m c=0:=(SingCpx k (_cH 0)).Z (m+1) |>.sub_mem hx hy
     by_cases hev:Even m
     · have hsum:∑ i:Fin (m+3),(-1:k) ^ i.val=1:=by
         rcases hev with ⟨r,rfl⟩;rw [← two_mul];exact hsum_even r
       refine ⟨Finsupp.single (σPos (m+2)) (c (σPos (m+1))) +
               Finsupp.single (σNeg (m+2)) (c (σNeg (m+1))),?_⟩
       change _cU k (_cH 0) (m+1) _=c
       rw [map_add,hd_pos,hd_neg,hsum,one_smul,one_smul,← hsplit (m+1) c]
     · have hodd:Odd m:=Nat.not_even_iff_odd.mp hev
       have hsum:∑ i:Fin (m+2),(-1:k) ^ i.val=1:=by
         rcases hodd with ⟨r,rfl⟩
         simpa [show 2 * r+1+2=2 * r+3 by omega] using hsum_even r
       rw [hsplit (m+1) c,map_add,hd_pos,hd_neg,hsum,one_smul,one_smul] at hcZ
       have hr1:c (σPos (m+1))=0:=by
         simpa [hpn m] using congrArg (fun f:Sing m (_cH 0) →₀ k=>f (σPos m)) hcZ
       have hr2:c (σNeg (m+1))=0:=by
         simpa [(hpn m).symm] using congrArg (fun f:Sing m (_cH 0) →₀ k=>f (σNeg m)) hcZ
       have hc0:c=0:=by rw [hsplit (m+1) c,hr1,hr2];simp
       exact ⟨0, by change _cU k (_cH 0) (m + 1) 0 = c; rw [map_zero, hc0]⟩
lemma _ak (k : Type) [Field k] {X : Type} [TopologicalSpace X]
   (U V:Set X) (hU:IsOpen U) (hV:IsOpen V) (hUV:U ∪ V=Set.univ) :
   let incl:Cpx.Hom (_bQ k (fun b:Bool=>if b then U else V)).toCpx (SingCpx k X) :=
     (_bQ k (fun b:Bool=>if b then U else V)).incl
   Cpx.QuasiIso incl :=
 _4 k (fun b:Bool=>if b then U else V)
   (fun b=>by cases b <;> assumption)
   (fun x=>by
     have:x ∈ U ∪ V:=by rw [hUV];trivial
     rcases this with hx | hx
     · exact ⟨true,hx⟩
     · exact ⟨false,hx⟩)
theorem _ae (k:Type) [Field k] :
   ∀ d : ℕ,
     (∀ i : ℕ,0 < i → i ≠ d → Subsingleton (SingH k i (_cH d))) ∧
     (1 ≤ d → Nonempty (SingH k d (_cH d) ≃ₗ[k] k))
 | 0=>⟨fun i hi _=>(_5 k).2 i hi,fun h=>by omega⟩
 | d+1=>by
   let U:Set (_cH (d+1)):=_b4 d
   let V:Set (_cH (d+1)):=_b3 d
   have hUo:IsOpen U:=isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
   have hVo:IsOpen V:=isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
   have hUV:U ∪ V=Set.univ:=by
     ext x;constructor
     · intro _;trivial
     · intro _;by_cases h:x.1=_cg d
       · right;intro hn
         have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) (h.symm.trans hn)
         simp [_cg,_ca] at this;norm_num at this
       · left;exact h
   haveI:=_G d
   haveI:=_F d
   have hq_small:=_ak k U V hUo hVo hUV
   let S:=_cR k U V
   have eUV:SingH k (d) (U ∩ V:Set (_cH (d+1))) ≃ₗ[k] SingH k d (_cH d) :=
     SingH.ofHomotopyEquiv k d (_bi d)
   have hSub_prod:∀ i,0 < i → Subsingleton ((_cB k U V).H i):=fun i hi=>by
     haveI h1:Subsingleton (SingH k i U):=_b k i U hi
     haveI h2:Subsingleton (SingH k i V):=_b k i V hi
     haveI h1':Subsingleton ((_bI k U).toCpx.H i) :=
       (LinearEquiv.ofBijective _ (_p k U i)).symm.toEquiv.subsingleton_congr.mpr h1
     haveI h2':Subsingleton ((_bI k V).toCpx.H i) :=
       (LinearEquiv.ofBijective _ (_p k V i)).symm.toEquiv.subsingleton_congr.mpr h2
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     have hx1:x.1 ∈ (_bI k U).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hx]
     have hx2:x.2 ∈ (_bI k V).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hx]
     have hy1:y.1 ∈ (_bI k U).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hy]
     have hy2:y.2 ∈ (_bI k V).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hy]
     have h1e:=(Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (Subsingleton.elim ((_bI k U).toCpx.mkH i x.1 hx1) ((_bI k U).toCpx.mkH i y.1 hy1))
     have h2e:=(Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (Subsingleton.elim ((_bI k V).toCpx.mkH i x.2 hx2) ((_bI k V).toCpx.mkH i y.2 hy2))
     rw [Cpx.mkH_eq_mkH_iff];rcases h1e with ⟨w1,hw1⟩;rcases h2e with ⟨w2,hw2⟩
     exact ⟨(w1,w2),Prod.ext hw1 hw2⟩
   let iso_sub:∀ (W:Set (_cH (d+1))) (i : ℕ),
       (_bI k W).toCpx.H i ≃ₗ[k] SingH k i W:=fun W i =>
     (LinearEquiv.ofBijective _ (_p k W i)).symm
   have hIso_sub:∀ (W:Set (_cH (d+1))) (i : ℕ),
       Nonempty ((_bI k W).toCpx.H i ≃ₗ[k] SingH k i W):=fun W i=>⟨iso_sub W i⟩
   have hsmall_equiv:∀ i,(_bQ k (fun b:Bool=>if b then U else V)).toCpx.H i ≃ₗ[k]
       SingH k i (_cH (d+1)):=fun i=>LinearEquiv.ofBijective _ (hq_small i)
   have hIH:=_ae k d
   constructor
   · intro i hi hne
     haveI hB:=hSub_prod i hi
     cases i with
     | zero=>omega
     | succ m =>
       have hm_ne:m ≠ d:=by omega
       cases m with
       | zero =>
         have hd1:1 ≤ d:=by omega
         haveI:PathConnectedSpace (_cH d):=by
           cases d with | zero=>omega | succ e=>exact _g e
         have hbij_UV:Function.Bijective (_cZ k (_cH d)):=(_b6 k (_cH d)).bijective
         have haug_inj:∀ a:(_bI k (U ∩ V)).toCpx.H 0,
             S.i.mapH 0 a=0 → a=0:=by
           intro a ha
           induction a using Cpx.H_ind with | h x hx =>
           rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff] at ha
           rcases ha with ⟨w,hw⟩
           have h1:(_bI k U).toCpx.d 0 w.1 =
               ⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩:=congrArg Prod.fst hw
           have haug0:aug k (_cH (d+1)) x.1=0:=by
             have:=congrArg (fun c:(_bI k U).toCpx.obj 0=>aug k (_cH (d+1)) c.1) h1
             rw [show aug k (_cH (d+1)) ((_bI k U).toCpx.d 0 w.1).1=0 from _bS k _ w.1.1] at this
             exact this.symm
           have hS_aug:_cZ k (_cH d) (SingH.ofHomotopyEquiv k 0 (_bi d)
               (iso_sub (U ∩ V) 0 ((_bI k (U ∩ V)).toCpx.mkH 0 x hx)))=0:=by
             change _cZ k (_cH d) (SingH.map k 0 (_bi d).toFun _)=0
             exact (_bw k (_bi d).toFun _).trans
               ((_J k (U ∩ V) x hx).trans haug0)
           have hzero:=hbij_UV.1 (hS_aug.trans (map_zero (_cZ k (_cH d))).symm)
           have hzero':iso_sub (U ∩ V) 0 ((_bI k (U ∩ V)).toCpx.mkH 0 x hx)=0 :=
             (SingH.ofHomotopyEquiv k 0 (_bi d)).injective (hzero.trans (map_zero _).symm)
           exact (iso_sub (U ∩ V) 0).injective (hzero'.trans (map_zero _).symm)
         refine (hsmall_equiv 1).symm.toEquiv.subsingleton_congr.mpr (subsingleton_iff.mpr fun a b => ?_)
         have hz:∀ z:(_bQ k (fun b:Bool=>if b then U else V)).toCpx.H 1,z=0:=fun z=>by
           have hdz:S.delta 0 z=0:=haug_inj _ (by
             change S.delta 0 z ∈ LinearMap.ker (S.i.mapH 0)
             rw [← S.exact_A 0];exact ⟨z,rfl⟩)
           have hzr:z ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hdz
           rcases hzr with ⟨w,rfl⟩
           rw [Subsingleton.elim w 0,map_zero]
         rw [hz a,hz b]
       | succ r =>
         haveI hs:Subsingleton (SingH k (r+1) (_cH d)):=hIH.1 (r+1) (by omega) hm_ne
         haveI hA:Subsingleton ((_bI k (U ∩ V)).toCpx.H (r+1)) :=
           (hIso_sub (U ∩ V) (r+1)).some.toEquiv.subsingleton_congr.mpr
             ((SingH.ofHomotopyEquiv k (r+1) (_bi d)).toEquiv.subsingleton_congr.mpr hs)
         exact (hsmall_equiv (r+2)).symm.toEquiv.subsingleton_congr.mpr
           (Cpx.subsingleton_of_exact (S.p.mapH (r+2)) (S.delta (r+1)) (S.exact_C (r+1)))
   · intro _
     cases d with
     | zero =>
       haveI hB1:Subsingleton ((_cB k U V).H 1):=hSub_prod 1 (by omega)
       have hδ_inj:Function.Injective (S.delta 0):=by
         rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
         intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       have hS0:=(_5 k).1.some
       have haug_S0:∃ φ : (_bI k (U ∩ V)).toCpx.H 0 →ₗ[k] k,
           LinearMap.ker φ = LinearMap.ker (S.i.mapH 0) ∧ Function.Surjective φ := by
         let φ := (_cZ k (_cH 0)).comp ((SingH.ofHomotopyEquiv k 0 (_bi 0)).toLinearMap.comp
           (iso_sub (U ∩ V) 0).toLinearMap)
         refine ⟨φ,?_,?_⟩
         · ext z
           simp only [LinearMap.mem_ker]
           constructor
           · intro hφ
             induction z using Cpx.H_ind with | h x hx =>
             have hx_aug:aug k (_cH (0+1)) x.1=0:=by
               have h1 : φ ((_bI k (U ∩ V)).toCpx.mkH 0 x hx) =
                   aug k (_cH (0+1)) x.1:=by
                 change _cZ k (_cH 0) (SingH.map k 0 (_bi 0).toFun _)=_
                 exact (_bw k (_bi 0).toFun _).trans
                   (_J k (U ∩ V) x hx)
               exact h1.symm.trans hφ
             rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
             let eU:=LinearEquiv.ofBijective ((_bG k U).f 0) (_Q k U 0)
             let eV:=LinearEquiv.ofBijective ((_bG k V).f 0) (_Q k V 0)
             let xU:(_bI k U).toCpx.obj 0:=⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩
             let xV:(_bI k V).toCpx.obj 0:=⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSR⟩
             have hU0:_cZ k U ((SingCpx k U).mkH 0 (eU.symm xU) trivial)=0 :=
               (_ci k U (eU.symm xU) trivial).trans ((_S k U xU).trans hx_aug)
             have hV0:_cZ k V ((SingCpx k V).mkH 0 (eV.symm xV) trivial)=0 :=
               (_ci k V (eV.symm xV) trivial).trans ((_S k V xV).trans hx_aug)
             have hzU:(SingCpx k U).mkH 0 (eU.symm xU) trivial=0 :=
               (_b6 k U).injective (hU0.trans (map_zero (_cZ k U)).symm)
             have hzV:(SingCpx k V).mkH 0 (eV.symm xV) trivial=0 :=
               (_b6 k V).injective (hV0.trans (map_zero (_cZ k V)).symm)
             have hzU':eU.symm xU ∈ (SingCpx k U).B 0 :=
               (Cpx.mkH_eq_zero_iff (SingCpx k U) 0 (eU.symm xU) trivial).mp hzU
             have hzV':eV.symm xV ∈ (SingCpx k V).B 0 :=
               (Cpx.mkH_eq_zero_iff (SingCpx k V) 0 (eV.symm xV) trivial).mp hzV
             rcases hzU' with ⟨wU,hwU⟩;rcases hzV' with ⟨wV,hwV⟩
             refine ⟨((_bG k U).f 1 wU,(_bG k V).f 1 wV),?_⟩
             refine Prod.ext ?_ ?_
             · exact Subtype.ext (by
                 change _cU k (_cH (0+1)) 0 ((SingCpx.map k (_bR U)).f 1 wU)=x.1
                 rw [← (SingCpx.map k (_bR U)).comm 0 wU,hwU]
                 exact congrArg Subtype.val (eU.apply_symm_apply xU))
             · exact Subtype.ext (by
                 change _cU k (_cH (0+1)) 0 ((SingCpx.map k (_bR V)).f 1 wV)=x.1
                 rw [← (SingCpx.map k (_bR V)).comm 0 wV,hwV]
                 exact congrArg Subtype.val (eV.apply_symm_apply xV))
           · intro hi
             induction z using Cpx.H_ind with | h x hx =>
             rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff] at hi
             rcases hi with ⟨w,hw⟩
             have h1:(_bI k U).toCpx.d 0 w.1 =
                 ⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩:=congrArg Prod.fst hw
             have haug0:aug k (_cH (0+1)) x.1=0:=by
               have:=congrArg (fun c:(_bI k U).toCpx.obj 0=>aug k (_cH (0+1)) c.1) h1
               rw [show aug k (_cH (0+1)) ((_bI k U).toCpx.d 0 w.1).1=0 from _bS k _ w.1.1] at this
               exact this.symm
             change _cZ k (_cH 0) (SingH.map k 0 (_bi 0).toFun _)=0
             exact (_bw k (_bi 0).toFun _).trans
               ((_J k (U ∩ V) x hx).trans haug0)
         · intro r
           let p0:_cH 0:=⟨EuclideanSpace.single 0 1,by simp⟩
           let w:SingH k 0 (_cH 0):=(SingCpx k (_cH 0)).mkH 0 (Finsupp.single (ContinuousMap.const _ p0) r) trivial
           have hw:_cZ k (_cH 0) w=r :=
             (_ci k (_cH 0) _ trivial).trans (by
               change (Finsupp.linearCombination k (fun _:Sing 0 (_cH 0)=>(1:k)))
                 (Finsupp.single (ContinuousMap.const _ p0) r)=r
               rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one])
           exact ⟨((iso_sub (U ∩ V) 0).trans (SingH.ofHomotopyEquiv k 0 (_bi 0))).symm w,by
             have h1:=((iso_sub (U ∩ V) 0).trans (SingH.ofHomotopyEquiv k 0 (_bi 0))).apply_symm_apply w
             exact (congrArg (_cZ k (_cH 0)) h1).trans hw⟩
       rcases haug_S0 with ⟨φ,hker,hsurj⟩
       haveI:Module.Finite k ((_bI k (U ∩ V)).toCpx.H 0) :=
         Module.Finite.equiv ((hIso_sub (U ∩ V) 0).some.trans
           ((SingH.ofHomotopyEquiv k 0 (_bi 0)).trans hS0)).symm
       have hfin_UV:Module.finrank k ((_bI k (U ∩ V)).toCpx.H 0)=2:=by
         rw [LinearEquiv.finrank_eq ((hIso_sub (U ∩ V) 0).some.trans
           ((SingH.ofHomotopyEquiv k 0 (_bi 0)).trans hS0)),Module.finrank_prod,
           Module.finrank_self]
       have hfin_ker:Module.finrank k (LinearMap.ker φ)=1:=by
         have hrn:=LinearMap.finrank_range_add_finrank_ker φ
         have hrg:LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
         rw [hrg,finrank_top,Module.finrank_self,hfin_UV] at hrn
         omega
       have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0) :=
         S.exact_A 0
       haveI:Module.Finite k ((_bQ k (fun b:Bool=>if b then U else V)).toCpx.H 1) :=
         Module.Finite.of_injective (S.delta 0) hδ_inj
       haveI:Module.Finite k (SingH k 1 (_cH 1)) :=
         Module.Finite.equiv (hsmall_equiv 1)
       have hfin_S1:Module.finrank k (SingH k 1 (_cH 1))=1:=by
         rw [← LinearEquiv.finrank_eq (hsmall_equiv 1)]
         exact (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
           ((congrArg (fun M:Submodule k _=>Module.finrank k M) (hrange_eq.trans hker.symm)).trans hfin_ker)
       exact ⟨LinearEquiv.ofFinrankEq (SingH k 1 (_cH 1)) k (by rw [hfin_S1,Module.finrank_self])⟩
     | succ e =>
       haveI hB1:Subsingleton ((_cB k U V).H (e+2)):=hSub_prod (e+2) (by omega)
       haveI hB0:Subsingleton ((_cB k U V).H (e+1)):=hSub_prod (e+1) (by omega)
       have hbij:Function.Bijective (S.delta (e+1)):=by
         constructor
         · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
           have hc':c ∈ LinearMap.range (S.p.mapH (e+2)):=by rw [S.exact_C (e+1)];exact hc
           rcases hc' with ⟨b,hb⟩
           rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
         · intro a
           have ha:S.i.mapH (e+1) a=0:=Subsingleton.elim _ _
           exact by change a ∈ LinearMap.range (S.delta (e + 1)); rw [S.exact_A (e + 1)]; exact ha
       have hIH_e:=(_ae k (e+1)).2 (by omega)
       exact ⟨(hsmall_equiv (e+2)).symm.trans
         ((LinearEquiv.ofBijective (S.delta (e+1)) hbij).trans
         ((hIso_sub (U ∩ V) (e+1)).some.trans
         ((SingH.ofHomotopyEquiv k (e+1) (_bi (e+1))).trans hIH_e.some)))⟩
theorem _aS (k:Type) [Field k] (d : ℕ)
   (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (hKc:IsCompact K) (hKconv:Convex ℝ K) (hKne:K.Nonempty) :
   (∀ i : ℕ,i ≠ d+1 → Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Kᶜ)) ∧
   Nonempty (RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) Kᶜ ≃ₗ[k] k):=by
 let E:=EuclideanSpace ℝ (Fin (d+1))
 rcases hKne with ⟨x₀,hx₀⟩
 obtain ⟨R₀,hR₀⟩:=hKc.isBounded.subset_ball x₀
 let R:=max R₀ 1
 have hR:0 < R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 have hKR:K ⊆ Metric.ball x₀ R:=le_trans hR₀ (Metric.ball_subset_ball (le_max_left _ _))
 have eCompl:=_ap d K hKc hKconv x₀ hx₀ R hR hKR
 haveI:ContractibleSpace E:=inferInstance
 let S:=(_bI k (Kᶜ : Set E)).ses
 have hIsoSub:∀ i,Nonempty ((_bI k (Kᶜ : Set E)).toCpx.H i ≃ₗ[k] SingH k i (_cH d)):=fun i =>
   ⟨(LinearEquiv.ofBijective _ (_p k (Kᶜ : Set E) i)).symm.trans
     (SingH.ofHomotopyEquiv k i eCompl)⟩
 have hE_van:∀ i,0 < i → Subsingleton (SingH k i E):=fun i hi =>
   _b k i E hi
 have hne_compl:Nonempty (Kᶜ : Set E) :=
   ⟨eCompl.invFun ⟨EuclideanSpace.single (0:Fin (d+1)) 1,by simp⟩⟩
 have hE0_surj:Function.Surjective (S.i.mapH 0):=by
   intro c
   let haugE:=_b6 k E
   rcases haugE.surjective (haugE c) with ⟨_,_⟩
   have hne_c:(Kᶜ : Set E).Nonempty:=⟨hne_compl.some.1,hne_compl.some.2⟩
   rcases hne_c with ⟨y,hy⟩
   let σ0:Sing 0 E:=ContinuousMap.const _ y
   have hσ0:Finsupp.single σ0 (haugE c) ∈ _ch k (Kᶜ : Set E) 0:=fun τ hτ => by
     have : τ = σ0:=by
       by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
     subst this;rintro _ ⟨_,rfl⟩;exact hy
   refine ⟨(_bI k (Kᶜ : Set E)).toCpx.mkH 0 ⟨Finsupp.single σ0 (haugE c),hσ0⟩ trivial,?_⟩
   apply haugE.injective
   have h1:S.i.mapH 0 ((_bI k (Kᶜ : Set E)).toCpx.mkH 0 ⟨Finsupp.single σ0 (haugE c),hσ0⟩ trivial) =
       (SingCpx k E).mkH 0 (Finsupp.single σ0 (haugE c)) trivial:=rfl
   rw [h1]
   change _cZ k E ((SingCpx k E).mkH 0 (Finsupp.single σ0 (haugE c)) trivial)=haugE c
   exact (_ci k E (Finsupp.single σ0 (haugE c)) trivial).trans (by
     change (Finsupp.linearCombination k (fun _:Sing 0 E=>(1:k))) (Finsupp.single σ0 (haugE c))=haugE c
     rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one])
 constructor
 · intro i hi
   cases i with
   | zero =>
     refine subsingleton_iff.mpr fun a b => ?_
     have h1:∀ z:RelH k 0 E Kᶜ,z=0:=fun z=>by
       rcases S.p_mapH_zero_surj z with ⟨c,rfl⟩
       rcases hE0_surj c with ⟨a',rfl⟩
       have:S.i.mapH 0 a' ∈ LinearMap.ker (S.p.mapH 0):=by rw [← S.exact_B 0];exact ⟨a',rfl⟩
       exact this
     rw [h1 a,h1 b]
   | succ m =>
     haveI hEm:Subsingleton (SingH k (m+1) E):=hE_van (m+1) (by omega)
     cases m with
     | zero =>
       have hd1:1 ≤ d:=by omega
       have hS0:Nonempty (SingH k 0 (_cH d) ≃ₗ[k] k):=by
         haveI:PathConnectedSpace (_cH d):=by
           cases d with | zero=>omega | succ e=>exact _g e
         exact ⟨_b6 k (_cH d)⟩
       haveI:Module.Finite k ((_bI k (Kᶜ : Set E)).toCpx.H 0) :=
         Module.Finite.equiv ((hIsoSub 0).some.trans hS0.some).symm
       have hfin_dom:Module.finrank k ((_bI k (Kᶜ : Set E)).toCpx.H 0)=1:=by
         rw [LinearEquiv.finrank_eq ((hIsoSub 0).some.trans hS0.some),Module.finrank_self]
       have hfin_cod:Module.finrank k (SingH k 0 E)=1:=by
         rw [LinearEquiv.finrank_eq (_b6 k E),Module.finrank_self]
       have hfin_ker:Module.finrank k (LinearMap.ker (S.i.mapH 0))=0:=by
         have hrn:=LinearMap.finrank_range_add_finrank_ker (S.i.mapH 0)
         rw [LinearMap.range_eq_top.mpr hE0_surj,finrank_top,hfin_cod,hfin_dom] at hrn
         omega
       have hδ_inj:Function.Injective (S.delta 0):=by
         rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0):=by
         exact S.exact_A 0
       have hfin_rel:Module.finrank k (RelH k 1 E Kᶜ)=0 :=
         (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
           ((congrArg (fun M:Submodule k _=>Module.finrank k M) hrange_eq).trans hfin_ker)
       haveI:Module.Finite k (RelH k 1 E Kᶜ):=by
         refine Module.Finite.of_injective (S.delta 0) hδ_inj
       exact Module.finrank_zero_iff.mp hfin_rel
     | succ r =>
       haveI hS_van:Subsingleton (SingH k (r+1) (_cH d)) :=
         (_ae k d).1 (r+1) (by omega) (by omega)
       haveI hSub_van:Subsingleton ((_bI k (Kᶜ : Set E)).toCpx.H (r+1)) :=
         (hIsoSub (r+1)).some.toEquiv.subsingleton_congr.mpr hS_van
       exact Cpx.subsingleton_of_exact (S.p.mapH (r+2)) (S.delta (r+1)) (S.exact_C (r+1))
 ·
   cases d with
   | zero =>
     haveI hE1:Subsingleton (SingH k 1 E):=hE_van 1 (by omega)
     have hδ_inj:Function.Injective (S.delta 0):=by
       rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
       have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
       rcases hc' with ⟨b,hb⟩
       rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
     haveI:Module.Finite k ((_bI k (Kᶜ : Set E)).toCpx.H 0) :=
       Module.Finite.equiv ((hIsoSub 0).some.trans (_5 k).1.some).symm
     haveI:Module.Finite k (RelH k 1 E Kᶜ):=Module.Finite.of_injective (S.delta 0) hδ_inj
     have hfin_dom:Module.finrank k ((_bI k (Kᶜ : Set E)).toCpx.H 0)=2:=by
       rw [LinearEquiv.finrank_eq ((hIsoSub 0).some.trans (_5 k).1.some)];simp
     have hfin_cod:Module.finrank k (SingH k 0 E)=1:=by
       rw [LinearEquiv.finrank_eq (_b6 k E),Module.finrank_self]
     have hfin_ker:Module.finrank k (LinearMap.ker (S.i.mapH 0))=1:=by
       have hrn:=LinearMap.finrank_range_add_finrank_ker (S.i.mapH 0)
       rw [LinearMap.range_eq_top.mpr hE0_surj,finrank_top,hfin_cod,hfin_dom] at hrn
       omega
     have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0):=by
       exact S.exact_A 0
     have hfin_rel:Module.finrank k (RelH k 1 E Kᶜ)=1 :=
       (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
         ((congrArg (fun M:Submodule k _=>Module.finrank k M) hrange_eq).trans hfin_ker)
     exact ⟨LinearEquiv.ofFinrankEq _ k (by
       dsimp only [E] at hfin_rel;rw [hfin_rel,Module.finrank_self])⟩
   | succ e =>
     haveI hE1:Subsingleton (SingH k (e+2) E):=hE_van (e+2) (by omega)
     haveI hE0:Subsingleton (SingH k (e+1) E):=hE_van (e+1) (by omega)
     have hbij:Function.Bijective (S.delta (e+1)):=by
       constructor
       · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH (e+2)):=by rw [S.exact_C (e+1)];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       · intro a;have:a ∈ LinearMap.range (S.delta (e+1)):=by rw [S.exact_A (e+1)];exact Subsingleton.elim _ _
         exact this
     exact ⟨(LinearEquiv.ofBijective (S.delta (e+1)) hbij).trans
       ((hIsoSub (e+1)).some.trans ((_ae k (e+1)).2 (by omega)).some)⟩
-- End of reused singular homology library (LocalHomologyThm & ChernOdd).
end LocalHomologyThm
end ChernOdd

namespace MO373281H1

open ChernOdd

private lemma relCpx_map_id {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    {A : Set X} :
    RelCpx.map R (ContinuousMap.id X) (fun _ h => h) = Cpx.Hom.id (RelCpx R X A) := by
  apply Cpx.Hom.ext; funext p; apply LinearMap.ext; intro x
  refine Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk (Finsupp.lmapDomain R R (Sing.map (ContinuousMap.id X)) c) =
    Submodule.Quotient.mk c
  congr 1
  have hsing : (Sing.map (ContinuousMap.id X) (p := p)) = id := by
    funext σ; ext t; rfl
  simp [hsing]

private lemma relCpx_map_comp {R : Type} [CommRing R] {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    RelCpx.map R (g.comp f) (hg.comp hf) =
      Cpx.Hom.comp (RelCpx.map R g hg) (RelCpx.map R f hf) := by
  apply Cpx.Hom.ext; funext p; apply LinearMap.ext; intro x
  refine Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk (Finsupp.lmapDomain R R (Sing.map (g.comp f)) c) =
    Submodule.Quotient.mk (Finsupp.lmapDomain R R (Sing.map g)
      (Finsupp.lmapDomain R R (Sing.map f) c))
  congr 1
  have h : (Finsupp.lmapDomain R R (Sing.map (g.comp f) (p := p))) =
      (Finsupp.lmapDomain R R (Sing.map g (p := p))).comp
        (Finsupp.lmapDomain R R (Sing.map f (p := p))) := by
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  exact LinearMap.congr_fun h c

private lemma relH_bij_of_homeomorph (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y}
    (e : X ≃ₜ Y) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) (i : ℕ) :
    Function.Bijective (RelH.map R i (⟨e, e.continuous⟩ : C(X, Y)) (fun x hx => (hAB x).mp hx)) := by
  let ef : C(X, Y) := ⟨e, e.continuous⟩
  let eg : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hinv : Set.MapsTo eg B A := fun y hy =>
    (hAB (e.symm y)).mpr (by simpa using hy)
  have hf : Set.MapsTo ef A B := fun x hx => (hAB x).mp hx
  have h1 : (RelH.map R i eg hinv).comp (RelH.map R i ef hf) = LinearMap.id := by
    change ((RelCpx.map R eg hinv).mapH i).comp ((RelCpx.map R ef hf).mapH i) = LinearMap.id
    rw [← Cpx.Hom.mapH_comp, ← relCpx_map_comp]
    have hcomp : eg.comp ef = ContinuousMap.id X := by ext x; simp [ef, eg]
    have : RelCpx.map R (eg.comp ef) (hinv.comp hf) =
        RelCpx.map R (ContinuousMap.id X) (fun _ h => h) := by
      congr 1
    rw [this, relCpx_map_id, Cpx.Hom.mapH_id]
  have h2 : (RelH.map R i ef hf).comp (RelH.map R i eg hinv) = LinearMap.id := by
    change ((RelCpx.map R ef hf).mapH i).comp ((RelCpx.map R eg hinv).mapH i) = LinearMap.id
    rw [← Cpx.Hom.mapH_comp, ← relCpx_map_comp]
    have hcomp : ef.comp eg = ContinuousMap.id Y := by ext y; simp [ef, eg]
    have : RelCpx.map R (ef.comp eg) (hf.comp hinv) =
        RelCpx.map R (ContinuousMap.id Y) (fun _ h => h) := by
      congr 1
    rw [this, relCpx_map_id, Cpx.Hom.mapH_id]
  exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun h1 x),
    Function.RightInverse.surjective (fun y => LinearMap.congr_fun h2 y)⟩

private lemma excision_open (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (U A : Set X) (hU : IsOpen U) (hA : IsOpen A) (hUA : U ∪ A = Set.univ) (i : ℕ) :
    Function.Bijective
      (RelH.map R i (_bR U) (show Set.MapsTo (_bR U) (Subtype.val ⁻¹' A) A from fun _ h => h)) := by
  let 𝒰 : Bool → Set X := fun b => if b then U else A
  have hopen : ∀ b, IsOpen (𝒰 b) := fun b => by cases b <;> assumption
  have hcov : ∀ x : X, ∃ b, x ∈ 𝒰 b := fun x => by
    have hx : x ∈ U ∪ A := by rw [hUA]; trivial
    rcases hx with hxU | hxA
    · exact ⟨true, hxU⟩
    · exact ⟨false, hxA⟩
  let subA : Cpx.SubCpx (_bQ R 𝒰).toCpx :=
    { sub := fun p => (_ch R A p).comap (_cq R 𝒰 p).subtype
      d_mem := fun p {x} hx => (_bI R A).d_mem p hx }
  let fA : Cpx.Hom subA.toCpx (_bI R A).toCpx :=
    { f := fun _ =>
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun _ _ => rfl }
  have hfA_bij : ∀ p, Function.Bijective (fA.f p) := fun p => by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : (_bI R A).toCpx.obj p => z.1) h))
    · intro ⟨c, hc⟩
      have hcU : c ∈ _cq R 𝒰 p := fun σ hσ => ⟨false, hc σ hσ⟩
      exact ⟨⟨⟨c, hcU⟩, hc⟩, rfl⟩
  let fC : Cpx.Hom subA.quotCpx (RelCpx R X A) :=
    { f := fun p => Submodule.mapQ (subA.sub p) (_ch R A p) (_cq R 𝒰 p).subtype
        (fun _ hx => hx)
      comm := fun _ x => Quotient.inductionOn' x fun _ => rfl }
  have hfC_q : Cpx.QuasiIso fC :=
    _aL subA.ses (_bI R A).ses fA (_bQ R 𝒰).incl fC
      (fun _ _ => rfl)
      (fun _ _ => rfl)
      (_k fA hfA_bij)
      (_4 R 𝒰 hopen hcov)
  let gLift : Cpx.Hom (SingCpx R U) (_bQ R 𝒰).toCpx :=
    { f := fun p =>
        { toFun := fun c => ⟨((_bG R U).f p c).1, fun σ hσ => ⟨true, ((_bG R U).f p c).2 σ hσ⟩⟩
          map_add' := fun x y => Subtype.ext (congrArg (fun z : (_bI R U).toCpx.obj p => z.1) (map_add ((_bG R U).f p) x y))
          map_smul' := fun r x => Subtype.ext (congrArg (fun z : (_bI R U).toCpx.obj p => z.1) (map_smul ((_bG R U).f p) r x)) }
      comm := fun p x => Subtype.ext (congrArg (fun z : (_bI R U).toCpx.obj p => z.1) ((_bG R U).comm p x)) }
  let g : Cpx.Hom (RelCpx R U (Subtype.val ⁻¹' A)) subA.quotCpx :=
    { f := fun p => Submodule.mapQ (_ch R (Subtype.val ⁻¹' A) p) (subA.sub p) (gLift.f p) (by
        classical
        intro c hc
        change ∀ τ, (Finsupp.mapDomain (Sing.map (_bR U)) c) τ ≠ 0 → Set.range τ ⊆ A
        intro τ hτ
        have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR U)) c).support :=
          Finsupp.mem_support_iff.mpr hτ
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ, hσ, rfl⟩
        rintro _ ⟨t, rfl⟩
        exact hc σ (_fMS hσ) ⟨t, rfl⟩)
      comm := fun p x => Quotient.inductionOn' x fun c => by
        change Submodule.Quotient.mk (gLift.f p ((SingCpx R U).d p c)) =
          Submodule.Quotient.mk ((_bQ R 𝒰).toCpx.d p (gLift.f (p + 1) c))
        rw [gLift.comm p c] }
  have hg_bij : ∀ p, Function.Bijective (g.f p) := fun p => by
    classical
    have hinj_map : Function.Injective (Sing.map (_bR U) (p := p)) := fun s₁ s₂ h => by
      ext t; exact congrArg (fun f : Sing p X => f t) h
    constructor
    · intro x y hxy
      rw [← sub_eq_zero, ← map_sub] at hxy
      rw [← sub_eq_zero]
      refine Quotient.inductionOn' (x - y) (fun c hc => ?_) hxy
      change Submodule.Quotient.mk (p := subA.sub p) (gLift.f p c) = 0 at hc
      rw [Submodule.Quotient.mk_eq_zero] at hc
      change c ∈ _ch R (Subtype.val ⁻¹' A) p |> fun h =>
        (Submodule.Quotient.mk (p := _ch R (Subtype.val ⁻¹' A) p) c = 0)
      rw [Submodule.Quotient.mk_eq_zero]
      intro σ hσ
      have hmem : (gLift.f p c).1 (Sing.map (_bR U) σ) ≠ 0 := by
        change (Finsupp.lmapDomain R R (Sing.map (_bR U)) c) (Sing.map (_bR U) σ) ≠ 0
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply hinj_map]
        exact hσ
      have hA_rng : Set.range (Sing.map (_bR U) σ) ⊆ A := hc (Sing.map (_bR U) σ) hmem
      rintro _ ⟨t, rfl⟩
      exact hA_rng ⟨t, rfl⟩
    · intro z
      refine Quotient.inductionOn' z fun x => ?_
      let xU : Sing p X →₀ R := Finsupp.filter (fun σ => Set.range σ ⊆ U) x.1
      let xA : Sing p X →₀ R := x.1 - xU
      have hxU_mem : xU ∈ _ch R U p := fun σ hσ => by
        by_contra hnot
        exact hσ (Finsupp.filter_apply_neg _ _ hnot)
      have hxU_q : xU ∈ _cq R 𝒰 p := fun σ hσ => ⟨true, hxU_mem σ hσ⟩
      have hxA_mem : xA ∈ _ch R A p := fun σ hσ => by
        by_cases hsubU : Set.range σ ⊆ U
        · exfalso
          apply hσ
          change x.1 σ - xU σ = 0
          dsimp only [xU]
          rw [Finsupp.filter_apply_pos (fun τ : Sing p X => Set.range τ ⊆ U) x.1 hsubU, sub_self]
        · have hxne : x.1 σ ≠ 0 := by
            intro h0
            apply hσ
            change x.1 σ - xU σ = 0
            dsimp only [xU]
            rw [h0, Finsupp.filter_apply_neg (fun τ : Sing p X => Set.range τ ⊆ U) x.1 hsubU, sub_self]
          rcases x.2 σ hxne with ⟨b, hb⟩
          cases b
          · exact hb
          · exact absurd hb hsubU
      rcases (_Q R U p).2 ⟨xU, hxU_mem⟩ with ⟨c, hc⟩
      refine ⟨Submodule.Quotient.mk c, ?_⟩
      change Submodule.Quotient.mk (p := subA.sub p) (gLift.f p c) =
        Submodule.Quotient.mk (p := subA.sub p) x
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      have hval : (gLift.f p c).1 = xU := congrArg Subtype.val hc
      change (gLift.f p c).1 - x.1 ∈ _ch R A p
      rw [hval]
      have : xU - x.1 = -xA := by dsimp only [xA]; abel
      rw [this]
      exact Submodule.neg_mem _ hxA_mem
  have hcomp : Cpx.Hom.comp fC g =
      RelCpx.map R (_bR U) (show Set.MapsTo (_bR U) (Subtype.val ⁻¹' A) A from fun _ h => h) := by
    apply Cpx.Hom.ext; funext p; apply LinearMap.ext; intro x
    refine Quotient.inductionOn' x fun c => rfl
  change Function.Bijective
    ((RelCpx.map R (_bR U) (show Set.MapsTo (_bR U) (Subtype.val ⁻¹' A) A from fun _ h => h)).mapH i)
  rw [← hcomp, Cpx.Hom.mapH_comp]
  exact (hfC_q i).comp (_k g hg_bij i)

private noncomputable def coordHomeo (n : ℕ) :
    OMA.S_mo_373281.ComplexCoordinates n ≃ₜ EuclideanSpace ℝ (Fin (n + n)) where
  toFun z := (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm
    (fun k => if h : k.val < n then (z ⟨k.val, h⟩).re else (z ⟨k.val - n, by omega⟩).im)
  invFun x i := ⟨x ⟨i.val, by omega⟩, x ⟨i.val + n, by omega⟩⟩
  left_inv z := by
    ext i
    apply Complex.ext
    · change (if h : i.val < n then (z ⟨i.val, h⟩).re else _) = (z i).re
      simp [i.isLt]
    · change (if h : i.val + n < n then _ else (z ⟨i.val + n - n, _⟩).im) = (z i).im
      have hnot : ¬ (i.val + n < n) := by omega
      simp [hnot]
  right_inv x := by
    ext k
    change (if h : k.val < n then (x ⟨k.val, by omega⟩) else (x ⟨k.val - n + n, by omega⟩)) = x k
    split_ifs with h
    · rfl
    · exact congrArg (fun j : Fin (n + n) => x j) (Fin.ext (by dsimp; omega))
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    split_ifs with h
    · exact Complex.continuous_re.comp (continuous_apply (⟨k.val, h⟩ : Fin n))
    · exact Complex.continuous_im.comp (continuous_apply (⟨k.val - n, by omega⟩ : Fin n))
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin (n + n)) =>
        ((x ⟨i.val, by omega⟩ : ℝ) : ℂ) + ((x ⟨i.val + n, by omega⟩ : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (⟨i.val, by omega⟩ : Fin (n + n))).continuous).add
        ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (⟨i.val + n, by omega⟩ : Fin (n + n))).continuous).mul
          continuous_const)
    exact hc.congr fun x => by apply Complex.ext <;> simp

private lemma not_subsingleton_open_nonempty {m : ℕ} (hm : m ≠ 0)
    (V : Set (OMA.S_mo_373281.ComplexCoordinates m)) (hV : IsOpen V) (hVne : V.Nonempty) :
    ¬ Subsingleton V := by
  intro hsub
  obtain ⟨y, hy⟩ := hVne
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hV y hy
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let w : OMA.S_mo_373281.ComplexCoordinates m := y + (r / 2 : ℂ) • Pi.single i0 (1 : ℂ)
  have hw_dist : dist w y < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one]
    have : (r / 2 : ℂ) = ((r / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw : w ∈ V := hrsub hw_dist
  have heq : (⟨w, hw⟩ : V) = ⟨y, hy⟩ := hsub.elim _ _
  have hcoord := congrFun (congrArg Subtype.val heq) i0
  simp only [w, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    add_eq_left] at hcoord
  have : (r / 2 : ℝ) = 0 := by exact_mod_cast hcoord
  linarith

private lemma local_homology_open (d : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hU : IsOpen U) (x₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (hx₀ : x₀ ∈ U) :
    (∀ i : ℕ, i ≠ d + 1 → Subsingleton (RelH ℚ i U {u : U | u.1 ≠ x₀})) ∧
    Nonempty (RelH ℚ (d + 1) U {u : U | u.1 ≠ x₀} ≃ₗ[ℚ] ℚ) := by
  have hA : IsOpen ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    isClosed_singleton.isOpen_compl
  have hUA : U ∪ ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases h : x = x₀
    · exact Or.inl (h ▸ hx₀)
    · exact Or.inr h
  have hExc : ∀ i : ℕ,
      RelH ℚ i U {u : U | u.1 ≠ x₀} ≃ₗ[ℚ]
        RelH ℚ i (EuclideanSpace ℝ (Fin (d + 1))) ({x₀}ᶜ) := fun i =>
    LinearEquiv.ofBijective _ (excision_open ℚ U {x₀}ᶜ hU hA hUA i)
  have hLoc := _aS ℚ d {x₀} isCompact_singleton (convex_singleton x₀) (Set.singleton_nonempty x₀)
  refine ⟨fun i hi => ?_, ?_⟩
  · exact (hExc i).toEquiv.subsingleton_congr.mpr (hLoc.1 i hi)
  · exact ⟨(hExc (d + 1)).trans hLoc.2.some⟩

end MO373281H1

theorem OMA.solution : OMA.R_mo_373281_R1.H1 := by
  intro n m U V hU hUne hV ⟨e⟩
  by_cases hn0 : n = 0
  · subst hn0
    by_contra hm0
    haveI : Subsingleton U :=
      ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    have hVne : V.Nonempty := let ⟨u⟩ := hUne.to_subtype; ⟨(e u).1, (e u).2⟩
    have hVsub : Subsingleton V := e.symm.injective.subsingleton
    exact MO373281H1.not_subsingleton_open_nonempty (Ne.symm hm0) V hV hVne hVsub
  · by_cases hm0 : m = 0
    · subst hm0
      haveI : Subsingleton V :=
        ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
      have hUsub : Subsingleton U := e.injective.subsingleton
      exact False.elim (MO373281H1.not_subsingleton_open_nonempty hn0 U hU hUne hUsub)
    · let φ := MO373281H1.coordHomeo n
      let ψ := MO373281H1.coordHomeo m
      let U' : Set (EuclideanSpace ℝ (Fin (n + n))) := φ.symm ⁻¹' U
      let V' : Set (EuclideanSpace ℝ (Fin (m + m))) := ψ.symm ⁻¹' V
      have hU' : IsOpen U' := hU.preimage φ.symm.continuous
      have hV' : IsOpen V' := hV.preimage ψ.symm.continuous
      obtain ⟨x₀, hx₀⟩ := hUne
      let x₀' : EuclideanSpace ℝ (Fin (n + n)) := φ x₀
      have hx₀' : x₀' ∈ U' := by simpa [U', x₀'] using hx₀
      let eU : U' ≃ₜ U :=
        { toFun := fun u => ⟨φ.symm u.1, u.2⟩
          invFun := fun u => ⟨φ u.1, by simp [U', u.2]⟩
          left_inv := fun u => Subtype.ext (φ.apply_symm_apply u.1)
          right_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
          continuous_toFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2)
          continuous_invFun := (φ.continuous.comp continuous_subtype_val).subtype_mk (fun u => by simp [U', u.2]) }
      let eV : V ≃ₜ V' :=
        { toFun := fun v => ⟨ψ v.1, by simp [V', v.2]⟩
          invFun := fun v => ⟨ψ.symm v.1, v.2⟩
          left_inv := fun v => Subtype.ext (ψ.symm_apply_apply v.1)
          right_inv := fun v => Subtype.ext (ψ.apply_symm_apply v.1)
          continuous_toFun := (ψ.continuous.comp continuous_subtype_val).subtype_mk (fun v => by simp [V', v.2])
          continuous_invFun := (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk (fun v => v.2) }
      let e' : U' ≃ₜ V' := (eU.trans e).trans eV
      let y₀' : EuclideanSpace ℝ (Fin (m + m)) := (e' ⟨x₀', hx₀'⟩).1
      have hy₀' : y₀' ∈ V' := (e' ⟨x₀', hx₀'⟩).2
      have hAB : ∀ u : U', u ∈ {u : U' | u.1 ≠ x₀'} ↔ e' u ∈ {v : V' | v.1 ≠ y₀'} := by
        intro u
        constructor
        · intro h heq
          apply h
          have : e' u = e' ⟨x₀', hx₀'⟩ := Subtype.ext heq
          exact congrArg Subtype.val (e'.injective this)
        · intro h heq
          apply h
          have : u = ⟨x₀', hx₀'⟩ := Subtype.ext heq
          exact congrArg Subtype.val (congrArg e' this)
      have hdim_eq : n + n = m + m := by
        by_contra hne
        let dn : ℕ := n + n - 1
        let dm : ℕ := m + m - 1
        have hdn : dn + 1 = n + n := by omega
        have hdm : dm + 1 = m + m := by omega
        let τn : EuclideanSpace ℝ (Fin (n + n)) ≃ₜ EuclideanSpace ℝ (Fin (dn + 1)) :=
          { toFun := fun x => (EuclideanSpace.equiv (Fin (dn + 1)) ℝ).symm (fun i => x (i.cast hdn))
            invFun := fun x => (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm (fun i => x (i.cast hdn.symm))
            left_inv := fun x => by ext i; simp
            right_inv := fun x => by ext i; simp
            continuous_toFun := (EuclideanSpace.equiv _ _).symm.continuous.comp
              (continuous_pi fun i => (EuclideanSpace.proj (i.cast hdn)).continuous)
            continuous_invFun := (EuclideanSpace.equiv _ _).symm.continuous.comp
              (continuous_pi fun i => (EuclideanSpace.proj (i.cast hdn.symm)).continuous) }
        let τm : EuclideanSpace ℝ (Fin (m + m)) ≃ₜ EuclideanSpace ℝ (Fin (dm + 1)) :=
          { toFun := fun x => (EuclideanSpace.equiv (Fin (dm + 1)) ℝ).symm (fun i => x (i.cast hdm))
            invFun := fun x => (EuclideanSpace.equiv (Fin (m + m)) ℝ).symm (fun i => x (i.cast hdm.symm))
            left_inv := fun x => by ext i; simp
            right_inv := fun x => by ext i; simp
            continuous_toFun := (EuclideanSpace.equiv _ _).symm.continuous.comp
              (continuous_pi fun i => (EuclideanSpace.proj (i.cast hdm)).continuous)
            continuous_invFun := (EuclideanSpace.equiv _ _).symm.continuous.comp
              (continuous_pi fun i => (EuclideanSpace.proj (i.cast hdm.symm)).continuous) }
        let U'' : Set (EuclideanSpace ℝ (Fin (dn + 1))) := τn.symm ⁻¹' U'
        let V'' : Set (EuclideanSpace ℝ (Fin (dm + 1))) := τm.symm ⁻¹' V'
        have hU'' : IsOpen U'' := hU'.preimage τn.symm.continuous
        have hV'' : IsOpen V'' := hV'.preimage τm.symm.continuous
        let x₀'' := τn x₀'
        have hx₀'' : x₀'' ∈ U'' := by simpa [U'', x₀''] using hx₀'
        let y₀'' := τm y₀'
        have hy₀'' : y₀'' ∈ V'' := by simpa [V'', y₀''] using hy₀'
        let fU : U'' ≃ₜ U' :=
          { toFun := fun u => ⟨τn.symm u.1, u.2⟩
            invFun := fun u => ⟨τn u.1, by simp [U'', u.2]⟩
            left_inv := fun u => Subtype.ext (τn.apply_symm_apply u.1)
            right_inv := fun u => Subtype.ext (τn.symm_apply_apply u.1)
            continuous_toFun := (τn.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2)
            continuous_invFun := (τn.continuous.comp continuous_subtype_val).subtype_mk (fun u => by simp [U'', u.2]) }
        let fV : V' ≃ₜ V'' :=
          { toFun := fun v => ⟨τm v.1, by simp [V'', v.2]⟩
            invFun := fun v => ⟨τm.symm v.1, v.2⟩
            left_inv := fun v => Subtype.ext (τm.symm_apply_apply v.1)
            right_inv := fun v => Subtype.ext (τm.apply_symm_apply v.1)
            continuous_toFun := (τm.continuous.comp continuous_subtype_val).subtype_mk (fun v => by simp [V'', v.2])
            continuous_invFun := (τm.symm.continuous.comp continuous_subtype_val).subtype_mk (fun v => v.2) }
        let e'' : U'' ≃ₜ V'' := (fU.trans e').trans fV
        have hAB'' : ∀ u : U'', u ∈ {u : U'' | u.1 ≠ x₀''} ↔ e'' u ∈ {v : V'' | v.1 ≠ y₀''} := by
          intro u
          have h2 : e'' ⟨x₀'', hx₀''⟩ = ⟨y₀'', hy₀''⟩ := Subtype.ext (by
            change τm (e' ⟨τn.symm (τn x₀'), _⟩).1 = τm y₀'
            simp only [Homeomorph.symm_apply_apply]
            rfl)
          constructor
          · intro h heq
            apply h
            have h1 : e'' u = ⟨y₀'', hy₀''⟩ := Subtype.ext heq
            exact congrArg Subtype.val (e''.injective (h1.trans h2.symm))
          · intro h heq
            apply h
            have h1 : u = ⟨x₀'', hx₀''⟩ := Subtype.ext heq
            exact congrArg Subtype.val ((congrArg e'' h1).trans h2)
        have hRelEquiv :
            ChernOdd.RelH ℚ (dn + 1) U'' {u : U'' | u.1 ≠ x₀''} ≃ₗ[ℚ]
              ChernOdd.RelH ℚ (dn + 1) V'' {v : V'' | v.1 ≠ y₀''} :=
          LinearEquiv.ofBijective _ (MO373281H1.relH_bij_of_homeomorph ℚ e'' hAB'' (dn + 1))
        have hLocU := MO373281H1.local_homology_open dn U'' hU'' x₀'' hx₀''
        have hLocV := MO373281H1.local_homology_open dm V'' hV'' y₀'' hy₀''
        have hSubV : Subsingleton (ChernOdd.RelH ℚ (dn + 1) V'' {v : V'' | v.1 ≠ y₀''}) :=
          hLocV.1 (dn + 1) (by omega)
        have hSubQ : Subsingleton ℚ :=
          (hLocU.2.some.symm.trans hRelEquiv).toEquiv.subsingleton_congr.mpr hSubV
        exact zero_ne_one (hSubQ.elim 0 1)
      omega
