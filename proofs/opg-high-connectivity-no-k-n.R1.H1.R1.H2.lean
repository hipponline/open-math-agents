import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H1_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-high-connectivity-no-k-n.R1.H2.R1.H2.lean (via LTS Wiki)
-- Wagner's theorem: copied from merged proofs/wp-apex-graph.R1.H1.lean (statement defs IsMinor/IsPlanar identical).
-- Adapted DartMap/Triangulate/Homology/StraightLine engine from proofs/wp-harborth-s-conjecture.R1.H1.lean
-- Credit: @carterleffen, @dzako, @bigdegenenergy, @hipponline
private theorem m9 {α : Type*} (f g : Equiv.Perm α) (x : α) : (f * g) x = f (g x) := rfl
private abbrev m8 := @Finset.card_insert_of_notMem
private abbrev m7 := @Equiv.swap_apply_of_ne_of_ne
namespace A1
abbrev C8:=EuclideanSpace ℝ (Fin 2)
def z9 {V:Type} (G:SimpleGraph V) (Xf:V → C8):Prop :=
 Function.Injective Xf ∧
  (∀ u v,G.Adj u v → ∀ w,Xf w ∉ openSegment ℝ (Xf u) (Xf v)) ∧
  (∀ u v x y,G.Adj u v → G.Adj x y → s(u,v)≠s(x,y) →
   Disjoint (openSegment ℝ (Xf u) (Xf v)) (openSegment ℝ (Xf x) (Xf y)))
lemma qke {V:Type} [Fintype V] (G:SimpleGraph V)
  (E5:Fintype.card V ≤ 2) :
  ∃ Xf:V → C8,z9 G Xf:=by
 classical
 let e:V ≃ Fin (Fintype.card V):=Fintype.equivFin V
 let Xf:V → C8:=fun v=>WithLp.toLp 2 ![((e v).val : ℝ),0]
 have Ya:Function.Injective Xf:=by
  intro u v h
  have h0:((e u).val : ℝ)=((e v).val : ℝ):=congrArg (fun p:C8=>p 0) h
  exact e.injective (Fin.ext (by exact_mod_cast h0))
 refine⟨Xf,Ya,?_,?_⟩
 ·
  intro u v Wz w hw
  have kw:w≠u:=by
   rintro rfl
   rcases hw with ⟨a,b,_,hb,Wu,h⟩
   have h0:a * ((e w).val : ℝ)+b * ((e v).val : ℝ)=((e w).val : ℝ):=by
    simpa[Xf] using congrArg (fun p:C8=>p 0) h
   have Ws:((e w).val : ℝ)≠((e v).val : ℝ):=by
    intro Wq;exact Wz.ne (e.injective (Fin.ext (by exact_mod_cast Wq)))
   rcases lt_or_gt_of_ne Ws with Xh | Zb <;> nlinarith
  have xz:w≠v:=by
   rintro rfl
   rcases hw with ⟨a,b,ha,_,Wu,h⟩
   have h0:a * ((e u).val : ℝ)+b * ((e w).val : ℝ)=((e w).val : ℝ):=by
    simpa[Xf] using congrArg (fun p:C8=>p 0) h
   have Ws:((e u).val : ℝ)≠((e w).val : ℝ):=by
    intro Wq;exact Wz.ne (e.injective (Fin.ext (by exact_mod_cast Wq)))
   rcases lt_or_gt_of_ne Ws with Xh | Zb <;> nlinarith
  have h3:3 ≤ Fintype.card V:=by
   have Wr:({u,v,w}:Finset V).card ≤ Fintype.card V:=Finset.card_le_univ _
   have hc:({u,v,w}:Finset V).card=3:=by
    rw[m8,m8,Finset.card_singleton]
    · simp[xz.symm]
    · simp[Wz.ne,kw.symm]
   omega
  omega
 ·
  intro u v x y Wz Wv Ws
  exfalso
  have Wq:s(u,v)=s(x,y):=by
   have h2 : ∀ z:V,z=u ∨ z=v:=by
    intro z
    by_contra hz
    push Not at hz
    have Wr:({u,v,z}:Finset V).card ≤ Fintype.card V:=Finset.card_le_univ _
    have hc:({u,v,z}:Finset V).card=3:=by
     rw[m8,m8,Finset.card_singleton]
     · simp[hz.2.symm]
     · simp[Wz.ne,hz.1.symm]
    omega
   rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl
   · exact (Wv.ne rfl).elim
   · rfl
   · exact Sym2.eq_swap
   · exact (Wv.ne rfl).elim
  exact Ws Wq
lemma Bk {V W:Type} {G:SimpleGraph V} {H:SimpleGraph W}
  (ι : V → W) (hι : Function.Injective ι) (hmap : ∀ u v,G.Adj u v → H.Adj (ι u) (ι v))
  {Xf:W → C8} (Xr:z9 H Xf) :
  z9 G (Xf ∘ ι):=by
 obtain⟨Ya,hv,he⟩:=Xr
 refine⟨Ya.comp hι,?_,?_⟩
 ·
  intro u v Wz w
  exact hv (ι u) (ι v) (hmap u v Wz) (ι w)
 ·
  intro u v x y Wz Wv Ws
  refine he (ι u) (ι v) (ι x) (ι y) (hmap u v Wz) (hmap x y Wv) ?_
  intro hs
  rcases Sym2.eq_iff.mp hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Ws (by rw[hι h1,hι h2])
  · exact Ws (by rw[hι h1,hι h2,Sym2.eq_swap])
namespace PermCycles
noncomputable section
open scoped Classical
def sJ {D:Type} (π : Equiv.Perm D):Setoid D where
 r := π.SameCycle
 iseqv:=⟨Equiv.Perm.SameCycle.refl π,fun h=>h.symm,fun h1 h2=>h1.trans h2⟩
abbrev zr {D:Type} (π : Equiv.Perm D):Type:=Quotient (sJ π)
def zb {D:Type} (π : Equiv.Perm D) (d:D):zr π :=
 Quotient.mk (sJ π) d
lemma qa {D:Type} (π : Equiv.Perm D) (a b:D) :
  zb π a=zb π b ↔ π.SameCycle a b :=
 Quotient.eq
lemma cY {D:Type} (π : Equiv.Perm D) (d:D) :
  zb π (π d)=zb π d :=
 (qa π (π d) d).mpr ⟨-1,by simp⟩
lemma Qx {D:Type} (π : Equiv.Perm D) (k : ℤ) (d:D) :
  zb π ((π ^ k) d)=zb π d :=
 (qa π _ d).mpr ⟨-k,by rw[← m9,← zpow_add];simp⟩
lemma q6 {D:Type} (π : Equiv.Perm D) (k : ℕ) (d:D) :
  zb π ((π ^ k) d)=zb π d:=by
 simpa using Qx π (k : ℤ) d
def qp {D:Type} (π : Equiv.Perm D) : ℕ :=
 Nat.card (zr π)
lemma qd {D:Type} [Fintype D] (π : Equiv.Perm D) :
  qp π = Fintype.card (zr π) :=
 Nat.card_eq_fintype_card
lemma q2 {D:Type} [Fintype D] (π : Equiv.Perm D) {a b:D}
  (h : π.SameCycle a b) : ∃ k : ℕ,0 < k ∧ (π ^ k) a=b:=by
 obtain⟨m,hm⟩:=h
 have jk:0 < orderOf π := orderOf_pos π
 let r : ℕ := Int.natMod m (orderOf π)
 have Yd:(π ^ r) a=b:=by
  have h1:(π ^ (r : ℤ)) = π ^ m:=by
   have Wy:(r : ℤ) ≡ m [ZMOD (orderOf π : ℤ)]:=by
    dsimp[r];rw[Int.natMod,Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
    exact Int.mod_modEq m _
   obtain⟨q,hq⟩:=Wy.dvd
   have pe:m=(r : ℤ)+(orderOf π : ℤ) * q:=by linarith
   rw[pe,zpow_add,zpow_mul,zpow_natCast,zpow_natCast,pow_orderOf_eq_one,one_zpow,mul_one]
  simpa[zpow_natCast] using congrArg (fun f:Equiv.Perm D=>f a) h1 |>.trans hm
 by_cases hr:0 < r
 · exact⟨r,hr,Yd⟩
 ·
  have vz:r=0:=by omega
  refine⟨orderOf π,jk,?_⟩
  rw[pow_orderOf_eq_one];simpa[vz] using Yd
lemma qb {D:Type} [Fintype D] (π : Equiv.Perm D) (a b:D) :
  π.SameCycle a b ↔ ∃ k : ℕ,(π ^ k) a=b:=by
 constructor
 · intro h;obtain⟨k,_,hk⟩:=q2 π h;exact⟨k,hk⟩
 · rintro⟨k,rfl⟩;exact⟨k,by simp⟩
lemma zk {D:Type} [Fintype D] (π : Equiv.Perm D) {a b:D}
  (h : π.SameCycle a b) :
  ∃ k : ℕ,0 < k ∧ (π ^ k) a=b ∧
   ∀ j,0 < j → j < k → (π ^ j) a≠a ∧ (π ^ j) a≠b:=by
 have yb : ∃ k : ℕ,0 < k ∧ (π ^ k) a=b:=q2 π h
 let k:=Nat.find yb
 have hk:0 < k ∧ (π ^ k) a=b:=Nat.find_spec yb
 refine⟨k,hk.1,hk.2,?_⟩
 intro j vd hjk
 constructor
 ·
  intro hja
  have Xh:k - j < k:=by omega
  have Xr:0 < k - j:=by omega
  have pd:(π ^ (k - j)) a=b:=by
   have:=hk.2
   rw[show k=(k - j)+j by omega,pow_add,m9,hja] at this
   exact this
  exact Nat.find_min yb Xh ⟨Xr,pd⟩
 ·
  intro hjb
  exact Nat.find_min yb hjk ⟨vd,hjb⟩
private lemma d2 {D:Type} (π : Equiv.Perm D) (a b x:D) (k : ℕ)
  (havoid : ∀ j,j < k → (π ^ j) x≠a ∧ (π ^ j) x≠b) :
  ((π * Equiv.swap a b) ^ k) x=(π ^ k) x:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  have hk:((π * Equiv.swap a b) ^ k) x=(π ^ k) x :=
   ih (fun j hj=>havoid j (Nat.lt_succ_of_lt hj))
  rw[pow_succ',m9,hk,m9,
   m7 (havoid k (Nat.lt_succ_self k)).1
    (havoid k (Nat.lt_succ_self k)).2,
   ← m9,← pow_succ']
lemma qx {D:Type} [Fintype D] (π : Equiv.Perm D)
  {a b:D} (Xx : ¬ π.SameCycle a b) :
  qp (π * Equiv.swap a b)+1=qp π := by
 let π' := π * Equiv.swap a b
 have Wu:a≠b:=fun h=>Xx (h ▸ Equiv.Perm.SameCycle.refl π a)
 have n7 : ∀ k : ℕ,(π ^ k) b≠a:=fun k hk=>Xx ⟨-(k : ℤ),by
  rw[← hk,← m9,← zpow_natCast,← zpow_add];simp⟩
 have x6 : ∀ k : ℕ,(π ^ k) a≠b:=fun k hk=>Xx ⟨k,by simpa using hk⟩
 obtain⟨kb,hkb0,hkb,t8⟩:=zk π (Equiv.Perm.SameCycle.refl π b)
 obtain⟨ka,hka0,hka,n0⟩:=zk π (Equiv.Perm.SameCycle.refl π a)
 have Z5 : ∀ j,j < kb → (π' ^ (j+1)) a=(π ^ (j+1)) b:=by
  intro j hj
  rw[pow_succ,m9]
  have h1 : π' a = π b:=by simp[π']
  rw[h1,pow_succ,m9]
  apply d2
  intro r hr
  refine⟨?_,?_⟩
  · rw[← m9,← pow_succ];exact n7 (r+1)
  · rw[← m9,← pow_succ];exact (t8 (r+1) (by omega) (by omega)).1
 have v2:(π' ^ kb) a=b:=by
  have:=Z5 (kb - 1) (by omega)
  rw[show kb - 1+1=kb by omega] at this
  exact this.trans hkb
 have r9 : ∀ j,j < ka → (π' ^ (j+1)) b=(π ^ (j+1)) a:=by
  intro j hj
  rw[pow_succ,m9]
  have h1 : π' b = π a:=by simp[π']
  rw[h1,pow_succ,m9]
  apply d2
  intro r hr
  refine⟨?_,?_⟩
  · rw[← m9,← pow_succ];exact (n0 (r+1) (by omega) (by omega)).1
  · rw[← m9,← pow_succ];exact x6 (r+1)
 have Z2 : π'.SameCycle a b:=(qb π' a b).mpr ⟨kb,v2⟩
 have M5 : ∀ x,π.SameCycle a x → π'.SameCycle a x:=by
  intro x hx
  obtain⟨k,_,hk⟩:=q2 π hx
  have Wy:(π ^ (k % ka)) a=x:=by
   rw[← hk]
   have Xc : ∀ q : ℕ,(π ^ (ka * q)) a=a:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hka,ih]
   conv_rhs=>rw[← Nat.div_add_mod k ka,add_comm,pow_add,m9,Xc]
  by_cases hm:k % ka=0
  ·
   have V3:x=a:=by simpa[hm] using Wy.symm
   rw[V3]
  ·
   have Xh:k % ka < ka:=Nat.mod_lt k hka0
   have zs:=r9 (k % ka - 1) (by omega)
   rw[show k % ka - 1+1=k % ka by omega,Wy] at zs
   exact Z2.trans ((qb π' b x).mpr ⟨k % ka,zs⟩)
 have L8 : ∀ x,π.SameCycle b x → π'.SameCycle a x:=by
  intro x hx
  obtain⟨k,_,hk⟩:=q2 π hx
  have Wy:(π ^ (k % kb)) b=x:=by
   rw[← hk]
   have Xc : ∀ q : ℕ,(π ^ (kb * q)) b=b:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hkb,ih]
   conv_rhs=>rw[← Nat.div_add_mod k kb,add_comm,pow_add,m9,Xc]
  by_cases hm:k % kb=0
  ·
   have:x=b:=by simpa[hm] using Wy.symm
   subst this;exact Z2
  ·
   have Xh:k % kb < kb:=Nat.mod_lt k hkb0
   have zs:=Z5 (k % kb - 1) (by omega)
   rw[show k % kb - 1+1=k % kb by omega,Wy] at zs
   exact (qb π' a x).mpr ⟨k % kb,zs⟩
 have S3 : ∀ x,¬ π.SameCycle a x → ¬ π.SameCycle b x →
   ∀ k : ℕ,(π' ^ k) x=(π ^ k) x:=by
  intro x Ye Xv k
  apply d2
  intro j _
  constructor
  ·
   intro Wq;exact Ye ⟨-(j : ℤ),by
    rw[← Wq,← m9,← zpow_natCast,← zpow_add];simp⟩
  ·
   intro Wq;exact Xv ⟨-(j : ℤ),by
    rw[← Wq,← m9,← zpow_natCast,← zpow_add];simp⟩
 have rX : ∀ x y,π'.SameCycle x y ↔
   π.SameCycle x y ∨
   ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)):=by
  intro x y
  constructor
  ·
   intro Wv
   by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
   ·
    by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
    · exact Or.inr ⟨hx,hy⟩
    ·
     push Not at hy
     obtain⟨k,hk⟩:=(qb π' y x).mp Wv.symm
     rw[S3 y hy.1 hy.2 k] at hk
     have Yq : π.SameCycle y x:=(qb π y x).mpr ⟨k,hk⟩
     rcases hx with Ye | Xv
     · exact (hy.1 (Ye.trans Yq.symm)).elim
     · exact (hy.2 (Xv.trans Yq.symm)).elim
   ·
    push Not at hx
    obtain⟨k,hk⟩:=(qb π' x y).mp Wv
    rw[S3 x hx.1 hx.2 k] at hk
    exact Or.inl ((qb π x y).mpr ⟨k,hk⟩)
  ·
   rintro (Wv | ⟨hx,hy⟩)
   ·
    by_cases Ye : π.SameCycle a x
    · exact (M5 x Ye).symm.trans (M5 y (Ye.trans Wv))
    ·
     by_cases Xv : π.SameCycle b x
     · exact (L8 x Xv).symm.trans (L8 y (Xv.trans Wv))
     ·
      obtain⟨k,hk⟩:=(qb π x y).mp Wv
      exact (qb π' x y).mpr ⟨k,(S3 x Ye Xv k).trans hk⟩
   ·
    have rg : π'.SameCycle a x:=hx.elim (M5 x) (L8 x)
    have np : π'.SameCycle a y:=hy.elim (M5 y) (L8 y)
    exact rg.symm.trans np
 let f:{o:zr π // o≠zb π b} → zr π' := fun o =>
  Quotient.liftOn o.1 (fun d=>zb π' d) (fun x y Wv =>
   (qa π' x y).mpr ((rX x y).mpr (Or.inl Wv)))
 have W5:Function.Bijective f:=by
  constructor
  ·
   rintro⟨o1,ho1⟩ ⟨o2,ho2⟩ Wq
   induction o1 using Quotient.ind with
   | _ x =>
    induction o2 using Quotient.ind with
    | _ y =>
     apply Subtype.ext
     have Wv:=(qa π' x y).mp Wq
     rcases (rX x y).mp Wv with h | ⟨hx,hy⟩
     · exact (qa π x y).mpr h
     ·
      have Xv : ¬ π.SameCycle b x:=fun h=>ho1 ((qa π x b).mpr h.symm)
      have kt : ¬ π.SameCycle b y:=fun h=>ho2 ((qa π y b).mpr h.symm)
      have Ye:=hx.resolve_right Xv
      have nx:=hy.resolve_right kt
      exact (qa π x y).mpr (Ye.symm.trans nx)
  ·
   intro o
   induction o using Quotient.ind with
   | _ x =>
    by_cases Xv : π.SameCycle b x
    ·
     refine⟨⟨zb π a,fun h=>Xx ((qa π a b).mp h)⟩,?_⟩
     exact (qa π' a x).mpr (L8 x Xv)
    · refine⟨⟨zb π x,fun h=>Xv ((qa π x b).mp h).symm⟩,rfl⟩
 have E5:=Fintype.card_of_bijective W5
 rw[Fintype.card_subtype_compl,Fintype.card_subtype_eq] at E5
 have Xr:1 ≤ Fintype.card (zr π) :=
  Fintype.card_pos_iff.mpr ⟨zb π a⟩
 rw[qd,qd]
 dsimp only[π'] at E5
 omega
lemma zi {D:Type} [Fintype D] (π : Equiv.Perm D)
  {a b:D} (Wu:a≠b) (D1 : π.SameCycle a b) :
  qp π + 1=qp (π * Equiv.swap a b):=by
 let π' := π * Equiv.swap a b
 have Xx : ¬ π'.SameCycle a b:=by
  obtain⟨m,Xe,hm,lR⟩:=zk π D1.symm
  have uC : ∀ j,j < m → (π' ^ (j+1)) a=(π ^ (j+1)) b:=by
   intro j hj
   rw[pow_succ,m9]
   have h1 : π' a = π b:=by simp[π']
   rw[h1,pow_succ,m9]
   apply d2
   intro r hr
   refine⟨?_,?_⟩
   · rw[← m9,← pow_succ];exact (lR (r+1) (by omega) (by omega)).2
   · rw[← m9,← pow_succ];exact (lR (r+1) (by omega) (by omega)).1
  have Q7:(π' ^ m) a=a:=by
   have:=uC (m - 1) (by omega)
   rw[show m - 1+1=m by omega] at this
   exact this.trans hm
  intro h
  obtain⟨k,hk⟩:=(qb π' a b).mp h
  have Wy:(π' ^ (k % m)) a=b:=by
   rw[← hk]
   have Xc : ∀ q : ℕ,(π' ^ (m * q)) a=a:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Q7,ih]
   conv_rhs=>rw[← Nat.div_add_mod k m,add_comm,pow_add,m9,Xc]
  by_cases h0:k % m=0
  · simp only[h0,pow_zero,Equiv.Perm.coe_one,id_eq] at Wy;exact Wu Wy
  ·
   have Xh:k % m < m:=Nat.mod_lt k Xe
   have hs:=uC (k % m - 1) (by omega)
   rw[show k % m - 1+1=k % m by omega,Wy] at hs
   exact (lR (k % m) (by omega) Xh).1 hs.symm
 have h:=qx π' Xx
 have Na : π' * Equiv.swap a b = π := by simp[π',mul_assoc]
 rwa[Na] at h
lemma Et {D:Type} [Fintype D] (π : Equiv.Perm D) (a b:D) :
  qp (π * Equiv.swap a b) ≤ qp π + 1:=by
 by_cases Wu:a=b
 ·
  subst Wu
  have h1:Equiv.swap a a=(1:Equiv.Perm D):=Equiv.swap_self a
  rw[h1,mul_one];omega
 ·
  by_cases hs : π.SameCycle a b
  · have:=zi π Wu hs;omega
  · have:=qx π hs;omega
lemma Ef {D:Type} [Fintype D] (π α : Equiv.Perm D)
  (hα : ∀ d,α (α d)=d) :
  2 * qp (π * α) ≤ 2 * qp π + (Finset.univ.filter fun d => α d≠d).card:=by
 generalize hk:(Finset.univ.filter fun d => α d≠d).card=k
 induction k using Nat.strong_induction_on generalizing α with
 | h k ih =>
  by_cases Xg:k=0
  ·
   subst Xg
   have hα1 : α = 1:=by
    ext d
    have Xk:d ∉ Finset.univ.filter (fun d => α d≠d):=by
     rw[Finset.card_eq_zero.mp hk];simp
    simpa using Xk
   simp[hα1]
  ·
   have Ws:(Finset.univ.filter fun d => α d≠d).Nonempty :=
    Finset.card_pos.mp (by omega)
   obtain⟨d,hd⟩:=Ws
   have mn : α d≠d:=(Finset.mem_filter.mp hd).2
   let t:=Equiv.swap d (α d)
   let α' := α * t
   have yY : ∀ x,α' (α' x)=x:=by
    intro x
    by_cases Xi:x=d
    · subst Xi;simp[α',t,hα]
    ·
     by_cases Yj:x = α d
     · subst Yj;simp[α',t]
     ·
      have Rm : α x≠d:=fun h=>Yj (by rw[← h,hα])
      have Qs : α x ≠ α d:=fun h=>Xi (α.injective h)
      simp[α',t,m7 Xi Yj,
       m7 Rm Qs,hα]
   have Zw:(Finset.univ.filter fun x => α' x≠x) =
     (Finset.univ.filter fun x => α x≠x) \ {d,α d}:=by
    ext x
    simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
     Finset.mem_insert,Finset.mem_singleton,not_or]
    by_cases Xi:x=d
    · subst Xi;simp[α',t,hα]
    ·
     by_cases Yj:x = α d
     · subst Yj;simp[α',t,hα]
     · simp[α',t,m7 Xi Yj,Xi,Yj]
   have Wr:({d,α d}:Finset D) ⊆ Finset.univ.filter fun x => α x≠x:=by
    intro x hx
    simp only[Finset.mem_insert,Finset.mem_singleton] at hx
    simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hx with rfl | rfl
    · exact mn
    · rw[hα];exact mn.symm
   have Y9:({d,α d}:Finset D).card=2:=by
    rw[m8 (by simp[mn.symm]),Finset.card_singleton]
   have sE:(Finset.univ.filter fun x => α' x≠x).card=k - 2:=by
    rw[Zw,Finset.card_sdiff_of_subset Wr,hk,Y9]
   have pj:2 ≤ k:=by rw[← hk,← Y9];exact Finset.card_le_card Wr
   have pr:=ih (k - 2) (by omega) α' yY sE
   have Xc : π * α = (π * α') * Equiv.swap d (α d):=by simp[α',t,mul_assoc]
   have zs:=Et (π * α') d (α d)
   rw[Xc]
   omega
lemma Ed {D:Type} [Fintype D] (α : Equiv.Perm D)
  (hsq : ∀ d,α (α d)=d) (Ws : ∀ d,α d≠d) :
  2 * (Fintype.card D / 2)=Fintype.card D:=by
 have Mj:Even (Fintype.card D):=by
  suffices ∀ s:Finset D,(∀ x ∈ s,α x ∈ s) → Even s.card from
   this Finset.univ (fun _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
   intro k3
   by_cases hs:s = ∅
   · subst hs;simp
   ·
    obtain⟨d,hd⟩:=Finset.nonempty_iff_ne_empty.mpr hs
    let s' := s \ {d,α d}
    have Wr:({d,α d}:Finset D) ⊆ s:=by
     intro x hx
     rcases Finset.mem_insert.mp hx with rfl | hx
     · exact hd
     · rw[Finset.mem_singleton.mp hx];exact k3 d hd
    have Xh:s' ⊂ s:=by
     refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
     intro Wq
     have:d ∈ s' := Wq.symm ▸ hd
     simp[s'] at this
    have jx : ∀ x ∈ s',α x ∈ s' := by
     intro x hx
     simp only[s',Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at hx ⊢
     refine⟨k3 x hx.1,fun h=>hx.2.2 (by rw[← h,hsq]),
      fun h=>hx.2.1 (α.injective h)⟩
    have mc := ih s' Xh jx
    have Y9:({d,α d}:Finset D).card=2:=by
     rw[m8 (by simp[(Ws d).symm]),Finset.card_singleton]
    have ku:s'.card+2=s.card:=by
     rw[← Y9,Finset.card_sdiff_of_subset Wr]
     have:=Finset.card_le_card Wr;omega
    rw[← ku]
    exact mc.add ⟨1,rfl⟩
 obtain⟨m,hm⟩:=Mj
 omega
def q9 {D:Type} (π : Equiv.Perm D) (x:D):Equiv.Perm {d:D // d≠x} where
 toFun d:=⟨if π d.1=x then π x else π d.1,by
  split_ifs with h
  · intro hxx;exact d.2 (π.injective (h.trans hxx.symm))
  · exact h⟩
 invFun d:=⟨if π⁻¹ d.1=x then π⁻¹ x else π⁻¹ d.1,by
  split_ifs with h
  · intro hxx;exact d.2 (π⁻¹.injective (h.trans hxx.symm))
  · exact h⟩
 left_inv d:=by
  apply Subtype.ext
  dsimp only
  by_cases h1 : π d.1=x
  ·
   simp only[h1,ite_true]
   have h2 : π⁻¹ (π x)=x:=by simp
   simp only[h2,ite_true]
   exact π.injective (by simp[h1])
  ·
   simp only[h1,ite_false]
   have h2 : π⁻¹ (π d.1)=d.1:=by simp
   simp only[h2,d.2,ite_false]
 right_inv d:=by
  apply Subtype.ext
  dsimp only
  by_cases h1 : π⁻¹ d.1=x
  ·
   simp only[h1,ite_true]
   have h2 : π (π⁻¹ x)=x:=by simp
   simp only[h2,ite_true]
   exact π⁻¹.injective (by simp[h1])
  ·
   simp only[h1,ite_false]
   have h2 : π (π⁻¹ d.1)=d.1:=by simp
   simp only[h2,d.2,ite_false]
@[local simp] lemma X7 {D:Type} (π : Equiv.Perm D) (x:D) (d:{d:D // d≠x}) :
  (q9 π x d).1=if π d.1=x then π x else π d.1:=rfl
lemma z3 {D:Type} [Fintype D] (π : Equiv.Perm D) (x:D)
  (a b:{d:D // d≠x}) :
  (q9 π x).SameCycle a b ↔ π.SameCycle a.1 b.1:=by
 constructor
 ·
  intro h
  obtain⟨k,hk⟩:=(qb (q9 π x) a b).mp h
  suffices ∀ (n : ℕ) (u:{d:D // d≠x}),π.SameCycle u.1 ((q9 π x ^ n) u).1 by
   simpa[hk] using this k a
  intro n
  induction n with
  | zero=>intro u;simp[Equiv.Perm.SameCycle.refl]
  | succ n ih =>
   intro u
   rw[pow_succ,m9]
   have zs : π.SameCycle u.1 (q9 π x u).1:=by
    dsimp[q9]
    split_ifs with h1
    · exact⟨2,by simp[pow_two,h1]⟩
    · exact⟨1,by simp⟩
   exact zs.trans (ih _)
 ·
  intro h
  obtain⟨k,hk⟩:=(qb π a.1 b.1).mp h
  clear h
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
   cases k with
   | zero =>
    have:a=b:=Subtype.ext (by simpa using hk)
    subst this;exact Equiv.Perm.SameCycle.refl _ _
   | succ k =>
    rw[pow_succ,m9] at hk
    by_cases yo : π a.1=x
    ·
     cases k with
     | zero =>
      simp only[pow_zero,Equiv.Perm.coe_one,id_eq] at hk
      exact (b.2 (hk.symm.trans yo)).elim
     | succ k' =>
      rw[pow_succ,m9,yo] at hk
      let Zv:{d:D // d≠x}:=⟨π x,fun hxx=>a.2 (π.injective (yo.trans hxx.symm))⟩
      have zs:(q9 π x).SameCycle a Zv :=
       ⟨1,by apply Subtype.ext;simp[q9,yo,Zv]⟩
      exact zs.trans (ih k' (by omega) Zv hk)
    ·
     let Zv:{d:D // d≠x}:=⟨π a.1,yo⟩
     have zs:(q9 π x).SameCycle a Zv :=
      ⟨1,by apply Subtype.ext;simp[q9,yo,Zv]⟩
     exact zs.trans (ih k (by omega) Zv hk)
lemma mB {D:Type} [Fintype D] (π : Equiv.Perm D) (x:D)
  (hx : π x≠x):qp (q9 π x)=qp π := by
 let f:zr (q9 π x) → zr π := fun o =>
  Quotient.liftOn o (fun d=>zb π d.1) (fun a b Wu =>
   (qa π a.1 b.1).mpr ((z3 π x a b).mp Wu))
 have hf:Function.Bijective f:=by
  constructor
  ·
   intro o1 o2 Wq
   induction o1 using Quotient.ind with
   | _ a =>
    induction o2 using Quotient.ind with
    | _ b =>
     exact (qa (q9 π x) a b).mpr
      ((z3 π x a b).mpr ((qa π a.1 b.1).mp Wq))
  ·
   intro o
   induction o using Quotient.ind with
   | _ d =>
    by_cases uz:d=x
    ·
     subst uz
     refine⟨zb (q9 π d) ⟨π d,hx⟩,?_⟩
     exact cY π d
    · exact⟨zb (q9 π x) ⟨d,uz⟩,rfl⟩
 rw[qd,qd]
 exact Fintype.card_of_bijective hf
lemma Hr {D:Type} [Fintype D] (π : Equiv.Perm D) (x:D)
  (hx : π x=x):qp (q9 π x)+1=qp π := by
 let f:zr (q9 π x) → {o:zr π // o≠zb π x}:=fun o =>
  Quotient.liftOn o (fun d=>⟨zb π d.1,by
   intro Wq
   obtain⟨k,hk⟩:=(qb π x d.1).mp ((qa π d.1 x).mp Wq).symm
   have yr : ∀ n : ℕ,(π ^ n) x=x:=by
    intro n;induction n with
    | zero=>rfl
    | succ n ih=>rw[pow_succ',m9,ih,hx]
   exact d.2 (hk.symm.trans (yr k))⟩) (fun a b Wu =>
   Subtype.ext ((qa π a.1 b.1).mpr ((z3 π x a b).mp Wu)))
 have hf:Function.Bijective f:=by
  constructor
  ·
   intro o1 o2 Wq
   induction o1 using Quotient.ind with
   | _ a =>
    induction o2 using Quotient.ind with
    | _ b =>
     exact (qa (q9 π x) a b).mpr
      ((z3 π x a b).mpr
       ((qa π a.1 b.1).mp (congrArg Subtype.val Wq)))
  ·
   rintro⟨o,ho⟩
   induction o using Quotient.ind with
   | _ d =>
    have uz:d≠x:=fun h=>ho (by subst h;rfl)
    exact⟨zb (q9 π x) ⟨d,uz⟩,Subtype.ext rfl⟩
 have hc:=Fintype.card_of_bijective hf
 rw[Fintype.card_subtype_compl,Fintype.card_subtype_eq] at hc
 have Xr:1 ≤ Fintype.card (zr π):=Fintype.card_pos_iff.mpr ⟨zb π x⟩
 rw[qd,qd]
 omega
lemma kC {A7 A8:Type} [Fintype A7] [Fintype A8]
  (e:A7 ≃ A8) (C2:Equiv.Perm A7) (D4:Equiv.Perm A8)
  (he : ∀ d,e (C2 d)=D4 (e d)) :
  qp C2=qp D4:=by
 have uQ : ∀ (n : ℕ) (d:A7),e ((C2 ^ n) d)=(D4 ^ n) (e d):=by
  intro n;induction n with
  | zero=>intro d;rfl
  | succ n ih=>intro d;rw[pow_succ',m9,he,ih,← m9,← pow_succ']
 have D1 : ∀ a b,C2.SameCycle a b ↔ D4.SameCycle (e a) (e b):=by
  intro a b
  rw[qb,qb]
  constructor
  · rintro⟨k,rfl⟩;exact⟨k,(uQ k a).symm⟩
  · rintro⟨k,hk⟩;exact⟨k,e.injective ((uQ k a).trans hk)⟩
 let f:zr C2 → zr D4:=fun o =>
  Quotient.liftOn o (fun d=>zb D4 (e d))
   (fun a b Wu=>(qa D4 _ _).mpr ((D1 a b).mp Wu))
 have hf:Function.Bijective f:=by
  constructor
  ·
   intro o1 o2 h
   induction o1 using Quotient.ind with
   | _ a =>
    induction o2 using Quotient.ind with
    | _ b =>
     exact (qa C2 a b).mpr ((D1 a b).mpr ((qa D4 _ _).mp h))
  ·
   intro o
   induction o using Quotient.ind with
   | _ y =>
    refine⟨zb C2 (e.symm y),?_⟩
    change zb D4 (e (e.symm y))=zb D4 y
    simp
 rw[qd,qd]
 exact Fintype.card_of_bijective hf
def E0 {D:Type} (π : Equiv.Perm D) (a b:D) (Wu:b≠a) :
  Equiv.Perm {x:D // x≠a ∧ x≠b} :=
 let e:{x:D // x≠a ∧ x≠b} ≃ {y:{x:D // x≠a} // y≠⟨b,Wu⟩} :=
  {
   toFun:=fun x=>⟨⟨x.1,x.2.1⟩,fun h=>x.2.2 (congrArg Subtype.val h)⟩
   invFun:=fun y=>⟨y.1.1,y.1.2,fun h=>y.2 (Subtype.ext h)⟩
   left_inv:=fun _ => rfl
   right_inv:=fun _ => rfl }
 e.trans ((q9 (q9 π a) ⟨b,Wu⟩).trans e.symm)
@[local simp] lemma z7 {D:Type} (π : Equiv.Perm D) (a b:D) (Wu:b≠a)
  (d:{x:D // x≠a ∧ x≠b}) :
  (E0 π a b Wu d).1 =
   if (if π d.1=a then π a else π d.1)=b
   then (if π b=a then π a else π b)
   else (if π d.1=a then π a else π d.1):=by
 dsimp only[E0,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
 rw[X7]
 by_cases h:(if π d.1=a then π a else π d.1)=b
 ·
  have h' : q9 π a ⟨d.1,d.2.1⟩=⟨b,Wu⟩:=Subtype.ext (by rw[X7];exact h)
  rw[if_pos h',if_pos h,X7]
 ·
  have h' : q9 π a ⟨d.1,d.2.1⟩≠⟨b,Wu⟩:=fun Wq =>
   h (by have:=congrArg Subtype.val Wq;rwa[X7] at this)
  rw[if_neg h',if_neg h,X7]
lemma vM {D:Type} [Fintype D] (π : Equiv.Perm D) (a b:D) (Wu:b≠a)
  (u v:{x:D // x≠a ∧ x≠b}) :
  (E0 π a b Wu).SameCycle u v ↔ π.SameCycle u.1 v.1:=by
 let e:{x:D // x≠a ∧ x≠b} ≃ {y:{x:D // x≠a} // y≠⟨b,Wu⟩} :=
  {
   toFun:=fun x=>⟨⟨x.1,x.2.1⟩,fun h=>x.2.2 (congrArg Subtype.val h)⟩
   invFun:=fun y=>⟨y.1.1,y.1.2,fun h=>y.2 (Subtype.ext h)⟩
   left_inv:=fun _ => rfl
   right_inv:=fun _ => rfl }
 have Xz : ∀ (n : ℕ) (x:{x:D // x≠a ∧ x≠b}),
   e (((E0 π a b Wu) ^ n) x)=((q9 (q9 π a) ⟨b,Wu⟩) ^ n) (e x):=by
  intro n;induction n with
  | zero=>intro x;rfl
  | succ n ih =>
   intro x
   rw[pow_succ',m9,pow_succ',m9,← ih]
   change e ((e.trans ((q9 (q9 π a) ⟨b,Wu⟩).trans e.symm)) _) = _
   simp
 have h1:(E0 π a b Wu).SameCycle u v ↔
   (q9 (q9 π a) ⟨b,Wu⟩).SameCycle (e u) (e v):=by
  rw[qb,qb]
  constructor
  · rintro⟨k,rfl⟩;exact⟨k,(Xz k u).symm⟩
  · rintro⟨k,hk⟩;exact⟨k,e.injective ((Xz k u).trans hk)⟩
 rw[h1,z3,z3]
 rfl
lemma aV {D:Type} [Fintype D] (π : Equiv.Perm D) (a b:D) (Wu:b≠a)
  (ha : π a≠a) (hb:q9 π a ⟨b,Wu⟩≠⟨b,Wu⟩) :
  qp (E0 π a b Wu)=qp π := by
 let e:{x:D // x≠a ∧ x≠b} ≃ {y:{x:D // x≠a} // y≠⟨b,Wu⟩} :=
  {
   toFun:=fun x=>⟨⟨x.1,x.2.1⟩,fun h=>x.2.2 (congrArg Subtype.val h)⟩
   invFun:=fun y=>⟨y.1.1,y.1.2,fun h=>y.2 (Subtype.ext h)⟩
   left_inv:=fun _ => rfl
   right_inv:=fun _ => rfl }
 have h1:qp (E0 π a b Wu)=qp (q9 (q9 π a) ⟨b,Wu⟩) :=
  kC e _ _ (fun x=>by
   change e ((e.trans ((q9 (q9 π a) ⟨b,Wu⟩).trans e.symm)) x) = _;simp)
 rw[h1,mB _ _ hb,mB _ _ ha]
def qc {D:Type} (π : Equiv.Perm D) (t:D):Equiv.Perm (Option D) where
 toFun
  | none=>some t
  | some d=>if π d=t then none else some (π d)
 invFun
  | none=>some (π⁻¹ t)
  | some d=>if d=t then none else some (π⁻¹ d)
 left_inv o:=by
  cases o with
  | none=>simp
  | some d =>
   dsimp only
   by_cases h : π d=t
   · rw[if_pos h];exact congrArg some (π.injective (by simp[h]))
   · rw[if_neg h];simp[h]
 right_inv o:=by
  cases o with
  | none=>simp
  | some d =>
   dsimp only
   by_cases h:d=t
   · subst h;simp
   · rw[if_neg h];simp[h]
lemma zc {D:Type} [Fintype D] (π : Equiv.Perm D) (t:D) :
  qp (qc π t)=qp π := by
 have Ws:qc π t none≠none:=by simp[qc]
 rw[← mB (qc π t) none Ws]
 let e:{o:Option D // o≠none} ≃ D :=
  {
   toFun:=fun o=>o.1.get (Option.isSome_iff_ne_none.mpr o.2)
   invFun:=fun d=>⟨some d,Option.some_ne_none d⟩
   left_inv:=fun o=>by cases h:o.1 with
    | none=>exact (o.2 h).elim
    | some d=>apply Subtype.ext;simp[h]
   right_inv:=fun d=>rfl }
 apply kC e (q9 (qc π t) none) π
 rintro⟨o,ho⟩
 cases o with
 | none=>exact (ho rfl).elim
 | some d =>
  by_cases h1 : π d=t <;> simp[e,q9,qc,h1]
def J8 {D:Type} (π : Equiv.Perm D):Equiv.Perm (Option D) where
 toFun
  | none=>none
  | some d=>some (π d)
 invFun
  | none=>none
  | some d=>some (π⁻¹ d)
 left_inv o:=by cases o <;> simp
 right_inv o:=by cases o <;> simp
lemma zV {D:Type} [Fintype D] (π : Equiv.Perm D) :
  qp (J8 π)=qp π + 1:=by
 have Wq:J8 π none=none:=rfl
 have h1:=Hr (J8 π) none Wq
 let e:{o:Option D // o≠none} ≃ D :=
  {
   toFun:=fun o=>o.1.get (Option.isSome_iff_ne_none.mpr o.2)
   invFun:=fun d=>⟨some d,Option.some_ne_none d⟩
   left_inv:=fun o=>by cases h:o.1 with
    | none=>exact (o.2 h).elim
    | some d=>apply Subtype.ext;simp[h]
   right_inv:=fun d=>rfl }
 have h2:qp (q9 (J8 π) none)=qp π := by
  apply kC e (q9 (J8 π) none) π
  rintro⟨o,ho⟩
  cases o with
  | none=>exact (ho rfl).elim
  | some d=>simp[e,q9,J8]
 rw[h2] at h1
 exact h1.symm
end
end PermCycles
open PermCycles
structure DartMap (D:Type) where
 α : Equiv.Perm D
 σ : Equiv.Perm D
 α_sq : ∀ d,α (α d)=d
 α_ne : ∀ d,α d≠d
namespace DartMap
noncomputable section
open scoped Classical
variable {D:Type} (M:DartMap D)
def φ : Equiv.Perm D:=M.σ * M.α
abbrev Vert:Type:=zr M.σ
abbrev Face:Type:=zr M.φ
def src (d:D):M.Vert:=zb M.σ d
def dst (d:D):M.Vert:=M.src (M.α d)
def face (d:D):M.Face:=zb M.φ d
def V : ℕ := qp M.σ
def F : ℕ := qp M.φ
def E : ℕ := let _ := M;Nat.card D / 2
lemma α_inv:M.α⁻¹ = M.α := by
 ext d;exact M.α.injective (by simp[M.α_sq])
lemma src_σ (d:D):M.src (M.σ d)=M.src d:=cY M.σ d
lemma face_φ (d:D):M.face (M.φ d)=M.face d:=cY M.φ d
lemma face_α (d:D):M.face (M.α d)=M.face (M.σ d):=by
 have h:M.φ (M.α d)=M.σ d:=by simp[φ,M.α_sq]
 rw[← h,M.face_φ]
def graph:SimpleGraph M.Vert where
 Adj u v:=u≠v ∧ ∃ d:D,M.src d=u ∧ M.dst d=v
 symm:=⟨by
  rintro u v ⟨Ws,d,h1,h2⟩
  exact⟨Ws.symm,M.α d,h2,by simpa[dst,M.α_sq] using h1⟩⟩
 loopless:=⟨by rintro u ⟨Ws,_⟩;exact Ws rfl⟩
def z4:Prop:=Nonempty D ∧ M.graph.Connected
def qj:Prop:=M.z4 ∧ M.V+M.F=M.E+2
def zf:Prop :=
 (∀ d:D,M.src d≠M.dst d) ∧
 (∀ d e:D,M.src d=M.src e → M.dst d=M.dst e → d=e)
def q8:Prop :=
 M.qj ∧ M.zf ∧ (∀ d:D,(M.φ ^ 3) d=d)
variable [Fintype D]
lemma H6:2 * M.E=Fintype.card D:=by
 rw[E,Nat.card_eq_fintype_card]
 exact Ed M.α M.α_sq M.α_ne
omit [Fintype D] in
lemma Di {d:D} (h:M.src d≠M.dst d):M.graph.Adj (M.src d) (M.dst d) :=
 ⟨h,d,rfl,rfl⟩
omit [Fintype D] in
lemma Wj (d:D):M.graph.Reachable (M.src d) (M.dst d):=by
 by_cases h:M.src d=M.dst d
 · rw[h]
 · exact (M.Di h).reachable
def qy (d:D):DartMap {x:D // x≠d ∧ x≠M.α d} where
 α :=
  {
   toFun:=fun x=>⟨M.α x.1,
    ⟨fun h=>x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h=>x.2.1 (M.α.injective h)⟩⟩
   invFun:=fun x=>⟨M.α x.1,
    ⟨fun h=>x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h=>x.2.1 (M.α.injective h)⟩⟩
   left_inv:=fun x=>Subtype.ext (M.α_sq x.1)
   right_inv:=fun x=>Subtype.ext (M.α_sq x.1) }
 σ := E0 (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d)
 α_sq:=fun x=>Subtype.ext (M.α_sq x.1)
 α_ne:=fun x h=>M.α_ne x.1 (congrArg Subtype.val h)
lemma bK (d:D) :
  Fintype.card {x:D // x≠d ∧ x≠M.α d}+2=Fintype.card D:=by
 have Wr:({d,M.α d}:Finset D) ⊆ Finset.univ:=Finset.subset_univ _
 have Y9:({d,M.α d}:Finset D).card=2:=by
  rw[m8 (by simp[(M.α_ne d).symm]),Finset.card_singleton]
 have Wq:Fintype.card {x:D // x≠d ∧ x≠M.α d} =
   (Finset.univ \ ({d,M.α d}:Finset D)).card:=by
  rw[Fintype.card_subtype]
  congr 1;ext x;simp[not_or]
 rw[Wq,Finset.card_sdiff_of_subset Wr,Finset.card_univ,Y9]
 have Yi:2 ≤ Fintype.card D:=by
  rw[← Y9,← Finset.card_univ];exact Finset.card_le_card Wr
 omega
lemma qZ (d:D):(M.qy d).E+1=M.E:=by
 have h1:=M.H6
 have h2:=(M.qy d).H6
 have h3:=M.bK d
 omega
omit [Fintype D] in
lemma nM (d:D) :
  (M.qy d).φ = E0 M.φ d (M.α d) (M.α_ne d):=by
 ext ⟨x,Yf,hxαd⟩
 have Te:M.α x≠d:=fun h=>hxαd (M.α.injective (h.trans (M.α_sq d).symm))
 have Hn:M.α x≠M.α d:=fun h=>Yf (M.α.injective h)
 have Bd:(M.σ * Equiv.swap d (M.α d)) (M.α x)=M.φ x:=by
  simp[φ,m7 Te Hn]
 have jX:(M.σ * Equiv.swap d (M.α d)) d=M.φ d:=by simp[φ]
 have xP:(M.σ * Equiv.swap d (M.α d)) (M.α d)=M.φ (M.α d):=by simp[φ,M.α_sq]
 change ((E0 (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d))
  ((M.qy d).α ⟨x,Yf,hxαd⟩)).1=(E0 M.φ d (M.α d) (M.α_ne d) ⟨x,Yf,hxαd⟩).1
 rw[z7,z7]
 change (if (if (M.σ * Equiv.swap d (M.α d)) (M.α x)=d then (M.σ * Equiv.swap d (M.α d)) d
   else (M.σ * Equiv.swap d (M.α d)) (M.α x))=M.α d
  then if (M.σ * Equiv.swap d (M.α d)) (M.α d)=d then (M.σ * Equiv.swap d (M.α d)) d
   else (M.σ * Equiv.swap d (M.α d)) (M.α d)
  else if (M.σ * Equiv.swap d (M.α d)) (M.α x)=d then (M.σ * Equiv.swap d (M.α d)) d
   else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = _
 simp only[Bd,jX,xP]
lemma zg {D:Type} [Fintype D] (π : Equiv.Perm D) {d x:D}
  (yr : π d=d) (hs : π.SameCycle d x):x=d:=by
 obtain⟨k,hk⟩:=(qb π d x).mp hs
 have Xz : ∀ n : ℕ,(π ^ n) d=d:=by
  intro n;induction n with
  | zero=>rfl
  | succ n ih=>rw[pow_succ',m9,ih,yr]
 exact hk.symm.trans (Xz k)
lemma Hi (d:D) (B2:M.z4) (Ws:M.src d≠M.dst d)
  (E5:4 ≤ Fintype.card D) :
  ¬ (M.σ (M.α d)=M.α d ∧ M.σ d=d):=by
 rintro⟨h1,h2⟩
 have sE:=M.bK d
 have Ze : Nonempty {x:D // x≠d ∧ x≠M.α d}:=Fintype.card_pos_iff.mp (by omega)
 obtain⟨⟨x,Yf,hxαd⟩⟩:=Ze
 have Le : ∀ {a b:M.Vert},M.graph.Walk a b →
   (a=M.src d ∨ a=M.dst d) → (b=M.src d ∨ b=M.dst d):=by
  intro a b w
  induction w with
  | nil=>exact id
  | @cons u z _ hadj _ ih =>
   intro hu
   apply ih
   rcases hadj with ⟨_,e,heu,hez⟩
   rcases hu with rfl | rfl
   ·
    have Zk:e=d:=zg M.σ h2 ((qa M.σ d e).mp heu.symm)
    subst Zk;exact Or.inr hez.symm
   ·
    have Zk:e=M.α d:=zg M.σ h1 ((qa M.σ (M.α d) e).mp heu.symm)
    subst Zk;exact Or.inl (by simpa[dst,M.α_sq] using hez.symm)
 obtain⟨w⟩:=B2.2 (M.src d) (M.src x)
 rcases Le w (Or.inl rfl) with Xi | Yj
 · exact Yf (zg M.σ h2 ((qa M.σ d x).mp Xi.symm))
 · exact hxαd (zg M.σ h1 ((qa M.σ (M.α d) x).mp Yj.symm))
lemma zh (d:D) (Ws:M.src d≠M.dst d)
  (a b:{x:D // x≠d ∧ x≠M.α d}) :
  (M.qy d).σ.SameCycle a b ↔
   M.σ.SameCycle a.1 b.1 ∨
   ((M.σ.SameCycle d a.1 ∨ M.σ.SameCycle (M.α d) a.1) ∧
   (M.σ.SameCycle d b.1 ∨ M.σ.SameCycle (M.α d) b.1)):=by
 let E2:=M.σ * Equiv.swap d (M.α d)
 change (E0 E2 d (M.α d) (M.α_ne d)).SameCycle a b ↔ _
 rw[vM]
 have V2 : ¬ M.σ.SameCycle d (M.α d):=fun h=>Ws ((qa M.σ _ _).mpr h)
 have Qm : ∀ x y:D,E2.SameCycle x y ↔
   M.σ.SameCycle x y ∨
   ((M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x) ∧
   (M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y)):=by
  have n7 : ∀ k : ℕ,(M.σ ^ k) (M.α d)≠d:=fun k hk =>
   V2 (Equiv.Perm.SameCycle.symm ⟨k,by simpa using hk⟩)
  have x6 : ∀ k : ℕ,(M.σ ^ k) d≠M.α d:=fun k hk=>V2 ⟨k,by simpa using hk⟩
  obtain⟨kb,hkb0,hkb,t8⟩:=zk M.σ (Equiv.Perm.SameCycle.refl M.σ (M.α d))
  obtain⟨ka,hka0,hka,n0⟩:=zk M.σ (Equiv.Perm.SameCycle.refl M.σ d)
  have Z5 : ∀ j,j < kb → (E2 ^ (j+1)) d=(M.σ ^ (j+1)) (M.α d):=by
   intro j hj
   rw[pow_succ,m9]
   have md : E2 d=M.σ (M.α d):=by simp[E2]
   rw[md,pow_succ,m9]
   apply d2
   intro r hr
   refine⟨?_,?_⟩
   · rw[← m9,← pow_succ];exact n7 (r+1)
   · rw[← m9,← pow_succ];exact (t8 (r+1) (by omega) (by omega)).1
  have v2:(E2 ^ kb) d=M.α d:=by
   have:=Z5 (kb - 1) (by omega)
   rw[show kb - 1+1=kb by omega] at this
   exact this.trans hkb
  have r9 : ∀ j,j < ka → (E2 ^ (j+1)) (M.α d)=(M.σ ^ (j+1)) d:=by
   intro j hj
   rw[pow_succ,m9]
   have md : E2 (M.α d)=M.σ d:=by simp[E2]
   rw[md,pow_succ,m9]
   apply d2
   intro r hr
   refine⟨?_,?_⟩
   · rw[← m9,← pow_succ];exact (n0 (r+1) (by omega) (by omega)).1
   · rw[← m9,← pow_succ];exact x6 (r+1)
  have Z2:E2.SameCycle d (M.α d):=(qb E2 d (M.α d)).mpr ⟨kb,v2⟩
  have M5 : ∀ x,M.σ.SameCycle d x → E2.SameCycle d x:=by
   intro x hx
   obtain⟨k,_,hk⟩:=q2 M.σ hx
   have Wy:(M.σ ^ (k % ka)) d=x:=by
    rw[← hk]
    have Xc : ∀ q : ℕ,(M.σ ^ (ka * q)) d=d:=by
     intro q;induction q with
     | zero=>simp
     | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hka,ih]
    conv_rhs=>rw[← Nat.div_add_mod k ka,add_comm,pow_add,m9,Xc]
   by_cases hm:k % ka=0
   ·
    have V3:x=d:=by simpa[hm] using Wy.symm
    rw[V3]
   ·
    have Xh:k % ka < ka:=Nat.mod_lt k hka0
    have zs:=r9 (k % ka - 1) (by omega)
    rw[show k % ka - 1+1=k % ka by omega,Wy] at zs
    exact Z2.trans ((qb E2 (M.α d) x).mpr ⟨k % ka,zs⟩)
  have L8 : ∀ x,M.σ.SameCycle (M.α d) x → E2.SameCycle d x:=by
   intro x hx
   obtain⟨k,_,hk⟩:=q2 M.σ hx
   have Wy:(M.σ ^ (k % kb)) (M.α d)=x:=by
    rw[← hk]
    have Xc : ∀ q : ℕ,(M.σ ^ (kb * q)) (M.α d)=M.α d:=by
     intro q;induction q with
     | zero=>simp
     | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hkb,ih]
    conv_rhs=>rw[← Nat.div_add_mod k kb,add_comm,pow_add,m9,Xc]
   by_cases hm:k % kb=0
   ·
    have:x=M.α d:=by simpa[hm] using Wy.symm
    subst this;exact Z2
   ·
    have Xh:k % kb < kb:=Nat.mod_lt k hkb0
    have zs:=Z5 (k % kb - 1) (by omega)
    rw[show k % kb - 1+1=k % kb by omega,Wy] at zs
    exact (qb E2 d x).mpr ⟨k % kb,zs⟩
  have S3 : ∀ x,¬ M.σ.SameCycle d x → ¬ M.σ.SameCycle (M.α d) x →
    ∀ k : ℕ,(E2 ^ k) x=(M.σ ^ k) x:=by
   intro x Ye Xv k
   apply d2
   intro j _
   constructor
   ·
    intro Wq;exact Ye ⟨-(j : ℤ),by
     rw[← Wq,← m9,← zpow_natCast,← zpow_add];simp⟩
   ·
    intro Wq;exact Xv ⟨-(j : ℤ),by
     rw[← Wq,← m9,← zpow_natCast,← zpow_add];simp⟩
  intro x y
  constructor
  ·
   intro Wv
   by_cases hx:M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x
   ·
    by_cases hy:M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y
    · exact Or.inr ⟨hx,hy⟩
    ·
     push Not at hy
     obtain⟨k,hk⟩:=(qb E2 y x).mp Wv.symm
     rw[S3 y hy.1 hy.2 k] at hk
     have Yq:M.σ.SameCycle y x:=(qb M.σ y x).mpr ⟨k,hk⟩
     rcases hx with Ye | Xv
     · exact (hy.1 (Ye.trans Yq.symm)).elim
     · exact (hy.2 (Xv.trans Yq.symm)).elim
   ·
    push Not at hx
    obtain⟨k,hk⟩:=(qb E2 x y).mp Wv
    rw[S3 x hx.1 hx.2 k] at hk
    exact Or.inl ((qb M.σ x y).mpr ⟨k,hk⟩)
  ·
   rintro (Wv | ⟨hx,hy⟩)
   ·
    by_cases Ye:M.σ.SameCycle d x
    · exact (M5 x Ye).symm.trans (M5 y (Ye.trans Wv))
    ·
     by_cases Xv:M.σ.SameCycle (M.α d) x
     · exact (L8 x Xv).symm.trans (L8 y (Xv.trans Wv))
     ·
      obtain⟨k,hk⟩:=(qb M.σ x y).mp Wv
      exact (qb E2 x y).mpr ⟨k,(S3 x Ye Xv k).trans hk⟩
   · exact (hx.elim (M5 x) (L8 x)).symm.trans (hy.elim (M5 y) (L8 y))
 exact Qm a.1 b.1
lemma wW (d:D) (B2:M.z4) (Ws:M.src d≠M.dst d)
  (E5:4 ≤ Fintype.card D) :
  (M.qy d).z4 ∧
  (M.qy d).V+1=M.V ∧
  (M.qy d).F=M.F ∧
  (M.qy d).E+1=M.E ∧
  ∃ (q:M.Vert → (M.qy d).Vert),
   Function.Surjective q ∧
   (∀ x:{x:D // x≠d ∧ x≠M.α d},q (M.src x.1)=(M.qy d).src x) ∧
   (∀ u v:M.Vert,q u=q v ↔ u=v ∨ (u=M.src d ∧ v=M.dst d) ∨ (u=M.dst d ∧ v=M.src d)):=by
 have hE:=M.qZ d
 have jM:=M.Hi d B2 Ws E5
 let E2:=M.σ * Equiv.swap d (M.α d)
 let Vt:=q9 E2 d
 have V2 : ¬ M.σ.SameCycle d (M.α d):=fun h=>Ws ((qa M.σ _ _).mpr h)
 have rl:qp E2+1=M.V:=qx M.σ V2
 have jX:E2 d≠d:=by
  intro h;have:M.σ (M.α d)=d:=by simpa[E2] using h
  exact V2 (Equiv.Perm.SameCycle.symm ⟨1,by simpa using this⟩)
 have Lb:q9 E2 d ⟨M.α d,M.α_ne d⟩≠⟨M.α d,M.α_ne d⟩:=by
  intro h
  have Xd:=congrArg Subtype.val h
  rw[X7] at Xd
  split_ifs at Xd with hif
  · exact jM ⟨by simpa[E2] using Xd,by simpa[E2] using hif⟩
  · exact V2 ⟨1,by simpa[E2] using Xd⟩
 have aS:(M.qy d).V=qp E2 :=
  aV E2 d (M.α d) (M.α_ne d) jX Lb
 have hV:(M.qy d).V+1=M.V:=by omega
 have Df:M.φ d≠d:=by
  intro h;apply Ws
  have:M.src (M.σ (M.α d))=M.src d:=congrArg M.src h
  rw[M.src_σ] at this
  exact this.symm
 have w2:q9 M.φ d ⟨M.α d,M.α_ne d⟩≠⟨M.α d,M.α_ne d⟩:=by
  intro h
  have Xd:=congrArg Subtype.val h
  rw[X7] at Xd
  split_ifs at Xd with hif
  · exact jM ⟨by simpa[φ] using Xd,by simpa[φ,M.α_sq] using hif⟩
  · exact V2 ⟨1,by simpa[φ,M.α_sq] using Xd⟩
 have hF:(M.qy d).F=M.F:=by
  change qp (M.qy d).φ = qp M.φ
  rw[M.nM d]
  exact aV M.φ d (M.α d) (M.α_ne d) Df w2
 have Bo : ∃ w:{x:D // x≠d ∧ x≠M.α d},M.src w.1=M.src d ∨ M.src w.1=M.dst d:=by
  by_cases h1:M.σ d≠d
  · refine⟨⟨M.σ d,h1,fun h=>V2 ⟨1,by simpa using h⟩⟩,Or.inl (M.src_σ d)⟩
  ·
   push Not at h1
   have h2:M.σ (M.α d)≠M.α d:=fun h=>jM ⟨h,h1⟩
   refine⟨⟨M.σ (M.α d),fun h=>V2 (Equiv.Perm.SameCycle.symm ⟨1,by simpa using h⟩),h2⟩,
    Or.inr (M.src_σ (M.α d))⟩
 obtain⟨B0,v4⟩:=Bo
 let q:M.Vert → (M.qy d).Vert:=fun u =>
  if u=M.src d ∨ u=M.dst d then (M.qy d).src B0
  else
   Quotient.liftOn u (fun x =>
    if h:x≠d ∧ x≠M.α d then (M.qy d).src ⟨x,h⟩ else (M.qy d).src B0)
    (fun x y Wv=>by
     split_ifs with hx hy hy
     · exact (qa _ _ _).mpr ((M.zh d Ws _ _).mpr (Or.inl Wv))
     ·
      push Not at hy
      have h1:M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x:=by
       rcases (by tauto:y=d ∨ y=M.α d) with rfl | rfl
       · exact Or.inl Wv.symm
       · exact Or.inr Wv.symm
      have h2:M.σ.SameCycle d B0.1 ∨ M.σ.SameCycle (M.α d) B0.1:=by
       rcases v4 with h | h
       · exact Or.inl ((qa M.σ _ _).mp h.symm)
       · exact Or.inr ((qa M.σ _ _).mp h.symm)
      exact (qa _ _ _).mpr ((M.zh d Ws _ _).mpr (Or.inr ⟨h1,h2⟩))
     ·
      push Not at hx
      have h1:M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y:=by
       rcases (by tauto:x=d ∨ x=M.α d) with rfl | rfl
       · exact Or.inl Wv
       · exact Or.inr Wv
      have h2:M.σ.SameCycle d B0.1 ∨ M.σ.SameCycle (M.α d) B0.1:=by
       rcases v4 with h | h
       · exact Or.inl ((qa M.σ _ _).mp h.symm)
       · exact Or.inr ((qa M.σ _ _).mp h.symm)
      exact (qa _ _ _).mpr ((M.zh d Ws _ _).mpr (Or.inr ⟨h2,h1⟩))
     · rfl)
 have Z8 : ∀ x:{x:D // x≠d ∧ x≠M.α d},q (M.src x.1)=(M.qy d).src x:=by
  intro x
  dsimp[q]
  split_ifs with h
  ·
   apply (qa _ _ _).mpr
   rw[M.zh d Ws]
   right
   constructor
   ·
    rcases v4 with h' | h'
    · exact Or.inl ((qa M.σ _ _).mp h'.symm)
    · exact Or.inr ((qa M.σ _ _).mp h'.symm)
   ·
    rcases h with h' | h'
    · exact Or.inl ((qa M.σ _ _).mp h'.symm)
    · exact Or.inr ((qa M.σ _ _).mp h'.symm)
  ·
   change (if h:x.1≠d ∧ x.1≠M.α d then (M.qy d).src ⟨x.1,h⟩
    else (M.qy d).src B0)=(M.qy d).src x
   simp[x.2]
 have gC:Function.Surjective q:=by
  intro v
  induction v using Quotient.ind with
  | _ x=>exact⟨M.src x.1,Z8 x⟩
 have jY : ∀ u v:M.Vert,
   q u=q v ↔ u=v ∨ (u=M.src d ∧ v=M.dst d) ∨ (u=M.dst d ∧ v=M.src d):=by
  intro u v
  induction u using Quotient.ind with
  | _ x =>
   induction v using Quotient.ind with
   | _ y =>
    change q (M.src x)=q (M.src y) ↔
     M.src x=M.src y ∨ (M.src x=M.src d ∧ M.src y=M.dst d) ∨ (M.src x=M.dst d ∧ M.src y=M.src d)
    have dC : ∀ z:D,M.src z=M.src d ∨ M.src z=M.dst d →
      q (M.src z)=(M.qy d).src B0:=fun z hz=>by simp[q,hz]
    by_cases hx:M.src x=M.src d ∨ M.src x=M.dst d
    ·
     by_cases hy:M.src y=M.src d ∨ M.src y=M.dst d
     ·
      rw[dC x hx,dC y hy]
      constructor
      ·
       intro _;rcases hx with h1 | h1 <;> rcases hy with h2 | h2
       · exact Or.inl (h1.trans h2.symm)
       · exact Or.inr (Or.inl ⟨h1,h2⟩)
       · exact Or.inr (Or.inr ⟨h1,h2⟩)
       · exact Or.inl (h1.trans h2.symm)
      · intro _;rfl
     ·
      push Not at hy
      have u4:y≠d ∧ y≠M.α d :=
       ⟨fun h=>hy.1 (by subst h;rfl),fun h=>hy.2 (by subst h;rfl)⟩
      rw[dC x hx,Z8 ⟨y,u4⟩]
      constructor
      ·
       intro Wq
       have Yo:=(M.zh d Ws B0 ⟨y,u4⟩).mp
        ((qa _ _ _).mp Wq)
       rcases Yo with h1 | ⟨_,h2 | h2⟩
       ·
        rcases v4 with h' | h'
        · exact (hy.1 ((qa M.σ _ _).mpr h1.symm |>.trans h')).elim
        · exact (hy.2 ((qa M.σ _ _).mpr h1.symm |>.trans h')).elim
       · exact (hy.1 ((qa M.σ _ _).mpr h2.symm)).elim
       · exact (hy.2 ((qa M.σ _ _).mpr h2.symm)).elim
      ·
       rintro (h | ⟨_,h2⟩ | ⟨_,h2⟩)
       ·
        rcases hx with h1 | h1
        · exact (hy.1 (h.symm.trans h1)).elim
        · exact (hy.2 (h.symm.trans h1)).elim
       · exact (hy.2 h2).elim
       · exact (hy.1 h2).elim
    ·
     push Not at hx
     have L2:x≠d ∧ x≠M.α d :=
      ⟨fun h=>hx.1 (by subst h;rfl),fun h=>hx.2 (by subst h;rfl)⟩
     by_cases hy:M.src y=M.src d ∨ M.src y=M.dst d
     ·
      rw[Z8 ⟨x,L2⟩,dC y hy]
      constructor
      ·
       intro Wq
       have Yo:=(M.zh d Ws ⟨x,L2⟩ B0).mp
        ((qa _ _ _).mp Wq)
       rcases Yo with h1 | ⟨h2 | h2,_⟩
       ·
        rcases v4 with h' | h'
        · exact (hx.1 ((qa M.σ _ _).mpr h1 |>.trans h')).elim
        · exact (hx.2 ((qa M.σ _ _).mpr h1 |>.trans h')).elim
       · exact (hx.1 ((qa M.σ _ _).mpr h2.symm)).elim
       · exact (hx.2 ((qa M.σ _ _).mpr h2.symm)).elim
      ·
       rintro (h | ⟨h1,_⟩ | ⟨h1,_⟩)
       ·
        rcases hy with h2 | h2
        · exact (hx.1 (h.trans h2)).elim
        · exact (hx.2 (h.trans h2)).elim
       · exact (hx.1 h1).elim
       · exact (hx.2 h1).elim
     ·
      push Not at hy
      have u4:y≠d ∧ y≠M.α d :=
       ⟨fun h=>hy.1 (by subst h;rfl),fun h=>hy.2 (by subst h;rfl)⟩
      rw[Z8 ⟨x,L2⟩,Z8 ⟨y,u4⟩]
      constructor
      ·
       intro Wq
       have Yo:=(M.zh d Ws ⟨x,L2⟩ ⟨y,u4⟩).mp
        ((qa _ _ _).mp Wq)
       rcases Yo with h1 | ⟨h2 | h2,_⟩
       · exact Or.inl ((qa M.σ _ _).mpr h1)
       · exact (hx.1 ((qa M.σ _ _).mpr h2.symm)).elim
       · exact (hx.2 ((qa M.σ _ _).mpr h2.symm)).elim
      ·
       rintro (h | ⟨h1,_⟩ | ⟨h1,_⟩)
       ·
        exact (qa _ _ _).mpr ((M.zh d Ws _ _).mpr
         (Or.inl ((qa M.σ _ _).mp h)))
       · exact (hx.1 h1).elim
       · exact (hx.2 h1).elim
 have J2:(M.qy d).z4:=by
  have:Nonempty (M.qy d).Vert:=⟨(M.qy d).src B0⟩
  refine⟨⟨B0⟩,⟨?_⟩⟩
  intro u' v'
  obtain⟨u,rfl⟩:=gC u'
  obtain⟨v,rfl⟩:=gC v'
  obtain⟨w⟩:=B2.2 u v
  induction w with
  | nil=>exact .rfl
  | @cons a b _ hadj _ ih =>
   have Wu:(M.qy d).graph.Reachable (q a) (q b):=by
    by_cases hqa:q a=q b
    · rw[hqa]
    ·
     rcases hadj with ⟨_,x,Ye,Xv⟩
     have L2:x≠d ∧ x≠M.α d:=by
      constructor
      · rintro rfl;exact hqa ((jY a b).mpr (Or.inr (Or.inl ⟨Ye.symm,Xv.symm⟩)))
      ·
       rintro rfl;exact hqa ((jY a b).mpr (Or.inr (Or.inr ⟨by simpa[dst] using Ye.symm,
        by simpa[dst,M.α_sq] using Xv.symm⟩)))
     have pv : (M.qy d).src ⟨x,L2⟩=q a:=(Z8 ⟨x,L2⟩).symm.trans (congrArg q Ye)
     have pb : (M.qy d).dst ⟨x,L2⟩=q b:=by
      have hα : (M.qy d).α ⟨x,L2⟩=⟨M.α x,
        ⟨fun h=>L2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
        fun h=>L2.1 (M.α.injective h)⟩⟩:=rfl
      change (M.qy d).src ((M.qy d).α ⟨x,L2⟩)=q b
      rw[hα,← Z8]
      exact congrArg q Xv
     exact SimpleGraph.Adj.reachable ⟨hqa,⟨x,L2⟩,pv,pb⟩
   exact Wu.trans ih
 exact⟨J2,hV,hF,hE,q,gC,Z8,jY⟩
theorem qL (B2:M.z4):M.V+M.F ≤ M.E+2:=by
 generalize hn:M.V=n
 induction n using Nat.strong_induction_on generalizing D with
 | h n ih =>
  by_cases hn1:n ≤ 1
  ·
   have h1:2 * M.F ≤ 2 * M.V+(Finset.univ.filter fun d=>M.α d≠d).card :=
    Ef M.σ M.α M.α_sq
   have Sh:(Finset.univ.filter fun d=>M.α d≠d).card=Fintype.card D:=by
    rw[Finset.filter_true_of_mem (fun d _ => M.α_ne d),Finset.card_univ]
   have nj:=M.H6
   rw[Sh] at h1
   omega
  ·
   have ry:2 ≤ M.V:=by omega
   obtain⟨qk⟩:=B2.1
   have hQ : ∃ v:M.Vert,v≠M.src qk:=by
    by_contra Wx
    push Not at Wx
    have yn:M.V ≤ 1:=by
     dsimp[V,qp]
     have:Fintype.card M.Vert ≤ Fintype.card ({M.src qk}:Set M.Vert) :=
      Fintype.card_le_of_injective (fun v=>⟨v,Wx v⟩) (fun a b h=>congrArg Subtype.val h)
     simpa using this
    omega
   obtain⟨v,hv⟩:=hQ
   obtain⟨w⟩:=B2.2 (M.src qk) v
   have Mm : ∃ d:D,M.src d≠M.dst d:=by
    cases w with
    | nil=>exact (hv rfl).elim
    | @cons _ b _ hadj _ =>
     rcases hadj with ⟨Ws,d,h1,h2⟩
     exact⟨d,by rw[h1,h2];exact Ws⟩
   obtain⟨d,Ws⟩:=Mm
   have nj:=M.H6
   have Vc:2 ≤ Fintype.card D:=by
    have:({d,M.α d}:Finset D).card=2:=by
     rw[m8 (by simp[(M.α_ne d).symm]),Finset.card_singleton]
    rw[← this];exact Finset.card_le_univ _
   by_cases dV:4 ≤ Fintype.card D
   ·
    obtain⟨J2,kn,xo,ra,_⟩:=M.wW d B2 Ws dV
    have pr:=ih (M.qy d).V (by omega) (M.qy d) J2 rfl
    omega
   ·
    have Y9:Fintype.card D=2:=by omega
    have rp:M.E=1:=by omega
    have fP : ∀ x:D,x=d ∨ x=M.α d:=by
     intro x
     by_contra hx
     push Not at hx
     have h3:({d,M.α d,x}:Finset D).card=3:=by
      rw[m8,m8,Finset.card_singleton]
      · simp[hx.2.symm]
      · simp[(M.α_ne d).symm,hx.1.symm]
     have:=Finset.card_le_univ ({d,M.α d,x}:Finset D)
     omega
    have Wf:M.σ d=d:=by
     rcases fP (M.σ d) with h | h
     · exact h
     · exact (Ws ((M.src_σ d).symm.trans (congrArg M.src h))).elim
    have yH:M.σ (M.α d)=M.α d:=by
     rcases fP (M.σ (M.α d)) with h | h
     · exact (Ws ((congrArg M.src h).symm.trans (M.src_σ (M.α d)))).elim
     · exact h
    have yA:M.φ d=M.α d:=by simp[φ,yH]
    have rq:M.F ≤ 1:=by
     have Jb : ∀ f:M.Face,f=M.face d:=by
      intro f
      induction f using Quotient.ind with
      | _ x =>
       rcases fP x with rfl | rfl
       · rfl
       · rw[← yA];exact M.face_φ d
     have:Fintype.card M.Face ≤ Fintype.card ({M.face d}:Set M.Face) :=
      Fintype.card_le_of_injective (fun f=>⟨f,Jb f⟩) (fun a b h=>congrArg Subtype.val h)
     rw[F,qd];simpa using this
    have uw:M.V ≤ 2:=by
     rw[V,qd]
     have:Fintype.card M.Vert ≤ Fintype.card D :=
      Fintype.card_le_of_surjective M.src (fun v=>by induction v using Quotient.ind with | _ x=>exact⟨x,rfl⟩)
     dsimp only[Vert] at this
     omega
    omega
def qw (d:D):DartMap {x:D // x≠d ∧ x≠M.α d} where
 α :=
  {
   toFun:=fun x=>⟨M.α x.1,
    ⟨fun h=>x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h=>x.2.1 (M.α.injective h)⟩⟩
   invFun:=fun x=>⟨M.α x.1,
    ⟨fun h=>x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
    fun h=>x.2.1 (M.α.injective h)⟩⟩
   left_inv:=fun x=>Subtype.ext (M.α_sq x.1)
   right_inv:=fun x=>Subtype.ext (M.α_sq x.1) }
 σ := E0 M.σ d (M.α d) (M.α_ne d)
 α_sq:=fun x=>Subtype.ext (M.α_sq x.1)
 α_ne:=fun x h=>M.α_ne x.1 (congrArg Subtype.val h)
lemma dY (d:D):(M.qw d).E+1=M.E:=by
 have h1:=M.H6
 have h2:=(M.qw d).H6
 have h3:=M.bK d
 omega
omit [Fintype D] in
lemma aH (d:D) :
  (M.qw d).φ = E0 (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d):=by
 ext ⟨x,Yf,hxαd⟩
 have Ls:(M.φ * Equiv.swap d (M.α d)) x=M.σ (M.α x):=by
  simp[φ,m7 Yf hxαd]
 have w7:(M.φ * Equiv.swap d (M.α d)) d=M.σ d:=by simp[φ,M.α_sq]
 have Hz:(M.φ * Equiv.swap d (M.α d)) (M.α d)=M.σ (M.α d):=by simp[φ]
 change ((E0 M.σ d (M.α d) (M.α_ne d)) ((M.qw d).α ⟨x,Yf,hxαd⟩)).1 =
  (E0 (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) ⟨x,Yf,hxαd⟩).1
 rw[z7,z7]
 simp only[Ls,w7,Hz]
 rfl
lemma dJ (d:D) (a b:{x:D // x≠d ∧ x≠M.α d}) :
  (M.qw d).σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 :=
 vM M.σ d (M.α d) (M.α_ne d) a b
lemma kG (d:D) (Xb:M.qj)
  (hkeep:M.src d=M.dst d ∨ ∃ e:D,e≠d ∧ e≠M.α d ∧ M.src e=M.src d ∧ M.dst e=M.dst d)
  (uw:2 ≤ M.V) :
  (M.qw d).qj ∧
  ∃ (ι : (M.qw d).Vert ≃ M.Vert),
   (∀ x:{x:D // x≠d ∧ x≠M.α d},ι ((M.qw d).src x)=M.src x.1) ∧
   (∀ u v:(M.qw d).Vert,(M.qw d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v)):=by
 have hE:=M.dY d
 have T7 : ∀ u:M.Vert,∃ x:{x:D // x≠d ∧ x≠M.α d},M.src x.1=u:=by
  intro u
  induction u using Quotient.ind with
  | _ y =>
   by_cases hy:y≠d ∧ y≠M.α d
   · exact⟨⟨y,hy⟩,rfl⟩
   ·
    rcases hkeep with Q7 | ⟨e,Zk,c6,hes,het⟩
    ·
     have yb : ∃ v:M.Vert,v≠M.src d:=by
      by_contra Wx;push Not at Wx
      have:M.V ≤ 1:=by
       dsimp[V,qp]
       have Yi:=Fintype.card_le_of_injective
        (fun v:M.Vert=>(⟨v,Wx v⟩:({M.src d}:Set M.Vert)))
        (fun a b h=>congrArg Subtype.val h)
       simpa using Yi
      omega
     obtain⟨v,hv⟩:=yb
     obtain⟨w⟩:=Xb.1.2 (M.src d) v
     have Th : ∃ e:D,M.src e=M.src d ∧ M.dst e≠M.src d:=by
      cases w with
      | nil=>exact (hv rfl).elim
      | @cons _ b _ hadj _ =>
       rcases hadj with ⟨Ws,e,jc,mz⟩
       exact⟨e,jc,mz.symm ▸ Ws.symm⟩
     obtain⟨e,hes,het⟩:=Th
     have Zk:e≠d:=fun h=>het (by subst h;exact Q7.symm)
     have c6:e≠M.α d:=fun h=>het (by subst h;simp[dst,M.α_sq])
     refine⟨⟨e,Zk,c6⟩,?_⟩
     rcases (by tauto:y=d ∨ y=M.α d) with rfl | rfl
     · exact hes
     · exact hes.trans Q7
    ·
     rcases (by tauto:y=d ∨ y=M.α d) with rfl | rfl
     · exact⟨⟨e,Zk,c6⟩,hes⟩
     ·
      refine⟨⟨M.α e,fun h=>c6 (M.α.injective (h.trans (M.α_sq d).symm)),
       fun h=>Zk (M.α.injective h)⟩,het⟩
 let f:(M.qw d).Vert → M.Vert:=fun u =>
  Quotient.liftOn u (fun x=>M.src x.1) (fun a b Wu =>
   (qa M.σ a.1 b.1).mpr ((M.dJ d a b).mp Wu))
 have W5:Function.Bijective f:=by
  constructor
  ·
   intro u v h
   induction u using Quotient.ind with
   | _ a =>
    induction v using Quotient.ind with
    | _ b =>
     exact (qa _ a b).mpr
      ((M.dJ d a b).mpr ((qa M.σ a.1 b.1).mp h))
  ·
   intro u
   obtain⟨x,hx⟩:=T7 u
   exact⟨(M.qw d).src x,hx⟩
 let ι : (M.qw d).Vert ≃ M.Vert:=Equiv.ofBijective f W5
 have u1 : ∀ x:{x:D // x≠d ∧ x≠M.α d},ι ((M.qw d).src x)=M.src x.1:=fun _ => rfl
 have W1 : ∀ u v:(M.qw d).Vert,(M.qw d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v):=by
  intro u v
  constructor
  ·
   rintro⟨Ws,x,rfl,rfl⟩
   exact⟨fun h=>Ws (ι.injective h),x.1,rfl,rfl⟩
  ·
   rintro⟨Ws,x,h1,h2⟩
   refine⟨fun h=>Ws (congrArg ι h),?_⟩
   by_cases hx:x≠d ∧ x≠M.α d
   ·
    refine⟨⟨x,hx⟩,ι.injective (by simpa[u1] using h1),
     ι.injective ?_⟩
    change M.src (M.α x) = ι v
    exact h2
   ·
    rcases hkeep with Q7 | ⟨e,Zk,c6,hes,het⟩
    ·
     exfalso
     rcases (by tauto:x=d ∨ x=M.α d) with rfl | rfl
     · exact Ws (h1.symm.trans (Q7.trans h2))
     ·
      have wx : M.src d = ι v:=by simpa[dst,M.α_sq] using h2
      exact Ws (h1.symm.trans (Q7.symm.trans wx))
    ·
     rcases (by tauto:x=d ∨ x=M.α d) with rfl | rfl
     ·
      refine⟨⟨e,Zk,c6⟩,ι.injective (by simpa[u1] using hes.trans h1),
       ι.injective ?_⟩
      change M.src (M.α e) = ι v
      exact het.trans h2
     ·
      refine⟨⟨M.α e,fun h=>c6 (M.α.injective (h.trans (M.α_sq d).symm)),
       fun h=>Zk (M.α.injective h)⟩,?_,?_⟩
      · exact ι.injective (by change M.src (M.α e) = ι u;exact het.trans h1)
      ·
       apply ι.injective
       change M.src (M.α (M.α e)) = ι v
       rw[M.α_sq]
       exact hes.trans (by simpa[dst,M.α_sq] using h2)
 have aS:(M.qw d).V=M.V:=by
  dsimp only[V];rw[qd,qd];exact Fintype.card_congr ι
 have Dw:Nonempty {x:D // x≠d ∧ x≠M.α d}:=by
  obtain⟨qk⟩:=Xb.1.1
  obtain⟨x,_⟩:=T7 (M.src qk)
  exact⟨x⟩
 have J2:(M.qw d).z4:=by
  refine⟨Dw,?_⟩
  let Yp:(M.qw d).graph ≃g M.graph:=⟨ι,fun {a b}=>(W1 a b).symm⟩
  exact Yp.connected_iff.mpr Xb.1.2
 have Zf:=(M.qw d).qL J2
 let H8:=M.φ * Equiv.swap d (M.α d)
 have fH:M.σ d≠d:=by
  intro h
  obtain⟨⟨x,Yf,_⟩,hx⟩:=T7 (M.src d)
  exact Yf (zg M.σ h ((qa M.σ d x).mp hx.symm))
 have gF:M.σ (M.α d)≠M.α d:=by
  intro h
  obtain⟨⟨x,_,hxαd⟩,hx⟩:=T7 (M.dst d)
  exact hxαd (zg M.σ h ((qa M.σ (M.α d) x).mp hx.symm))
 have w7:H8 d≠d:=by simpa[H8,φ,M.α_sq] using fH
 have w2:q9 H8 d ⟨M.α d,M.α_ne d⟩≠⟨M.α d,M.α_ne d⟩:=by
  intro h
  have Xd:=congrArg Subtype.val h
  rw[X7] at Xd
  split_ifs at Xd with hif
  ·
   have h1:M.σ (M.α d)=d:=by simpa[H8,φ] using hif
   have h2:M.σ d=M.α d:=by simpa[H8,φ,M.α_sq] using Xd
   obtain⟨⟨x,Yf,hxαd⟩,hx⟩:=T7 (M.src d)
   obtain⟨k,hk⟩:=(qb M.σ d x).mp ((qa M.σ d x).mp hx.symm)
   have Ac : ∀ n : ℕ,(M.σ ^ n) d=d ∨ (M.σ ^ n) d=M.α d:=by
    intro n;induction n with
    | zero=>exact Or.inl rfl
    | succ n ih =>
     rw[pow_succ',m9]
     rcases ih with h' | h'
     · rw[h',h2];exact Or.inr rfl
     · rw[h',h1];exact Or.inl rfl
   rcases Ac k with h' | h'
   · exact Yf (hk.symm.trans h')
   · exact hxαd (hk.symm.trans h')
  · exact gF (by simpa[H8,φ] using Xd)
 have s9:(M.qw d).F=qp H8:=by
  change qp (M.qw d).φ = qp H8
  rw[M.aH d]
  exact aV H8 d (M.α d) (M.α_ne d) w7 w2
 have uX:(M.qw d).F+1=M.F:=by
  have fV:=Xb.2
  dsimp only[H8] at s9
  dsimp only[F] at s9 fV Zf ⊢
  by_cases D1:M.φ.SameCycle d (M.α d)
  ·
   have Yc:=zi M.φ (M.α_ne d).symm D1
   omega
  ·
   have kz:=qx M.φ D1
   omega
 have Xm : (M.qw d).qj:=by
  refine⟨J2,?_⟩
  have:=Xb.2
  omega
 exact⟨Xm,ι,u1,W1⟩
def q0 (d:D):DartMap (Option (Option D)) where
 α :=
  {
   toFun
    | none=>some none
    | some none=>none
    | some (some x)=>some (some (M.α x))
   invFun
    | none=>some none
    | some none=>none
    | some (some x)=>some (some (M.α x))
   left_inv o:=by rcases o with _ | (_ | x) <;> simp[M.α_sq]
   right_inv o:=by rcases o with _ | (_ | x) <;> simp[M.α_sq] }
 σ := J8 (qc M.σ d)
 α_sq o:=by rcases o with _ | (_ | x) <;> simp[M.α_sq]
 α_ne o:=by
  rcases o with _ | (_ | x)
  · simp
  · simp
  · simp[M.α_ne x]
def qg (qe qq:D):DartMap (Option (Option D)) where
 α :=
  {
   toFun
    | none=>some none
    | some none=>none
    | some (some x)=>some (some (M.α x))
   invFun
    | none=>some none
    | some none=>none
    | some (some x)=>some (some (M.α x))
   left_inv o:=by rcases o with _ | (_ | x) <;> simp[M.α_sq]
   right_inv o:=by rcases o with _ | (_ | x) <;> simp[M.α_sq] }
 σ := qc (qc M.σ qe) (some qq)
 α_sq o:=by rcases o with _ | (_ | x) <;> simp[M.α_sq]
 α_ne o:=by
  rcases o with _ | (_ | x)
  · simp
  · simp
  · simp[M.α_ne x]
end
end DartMap
namespace DartMap
noncomputable section
open scoped Classical
variable {D:Type} [Fintype D] (M:DartMap D)
def qr (f:M.Face) : ℕ :=
 (Finset.univ.filter fun d:D=>M.face d=f).card
lemma u2 (f:M.Face):0 < M.qr f:=by
 induction f using Quotient.ind with
 | _ d =>
  exact Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ d,rfl⟩⟩
lemma q5 (d:D) :
  (M.φ ^ M.qr (M.face d)) d=d ∧
  ∀ k,0 < k → k < M.qr (M.face d) → (M.φ ^ k) d≠d:=by
 obtain⟨m,Xe,hmd,Xw⟩:=zk M.φ (Equiv.Perm.SameCycle.refl M.φ d)
 let s:Finset D:=Finset.univ.filter fun x:D=>M.face x=M.face d
 let g:Fin m → s:=fun j=>⟨(M.φ ^ j.val) d,Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,q6 M.φ j.val d⟩⟩
 have hg:Function.Bijective g:=by
  constructor
  ·
   intro a b Wu
   have Xd:(M.φ ^ a.val) d=(M.φ ^ b.val) d:=congrArg Subtype.val Wu
   by_contra Ws
   rcases lt_or_gt_of_ne (fun h=>Ws (Fin.ext h)) with Xh | Zb
   ·
    have K9:(M.φ ^ (b.val - a.val)) d=d:=by
     apply (M.φ ^ a.val).injective
     rw[← m9,← pow_add,show a.val+(b.val - a.val)=b.val by omega]
     exact Xd.symm
    exact (Xw (b.val - a.val) (by omega) (by omega)).1 K9
   ·
    have K9:(M.φ ^ (a.val - b.val)) d=d:=by
     apply (M.φ ^ b.val).injective
     rw[← m9,← pow_add,show b.val+(a.val - b.val)=a.val by omega]
     exact Xd
    exact (Xw (a.val - b.val) (by omega) (by omega)).1 K9
  ·
   rintro⟨x,hx⟩
   have D1:M.φ.SameCycle d x:=((qa M.φ x d).mp (Finset.mem_filter.mp hx).2).symm
   obtain⟨k,_,hk⟩:=q2 M.φ D1
   have Xc : ∀ q : ℕ,(M.φ ^ (m * q)) d=d:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hmd,ih]
   have Wy:(M.φ ^ (k % m)) d=x:=by
    rw[← hk]
    conv_rhs=>rw[← Nat.div_add_mod k m,add_comm,pow_add,m9,Xc]
   exact⟨⟨k % m,Nat.mod_lt k Xe⟩,Subtype.ext Wy⟩
 have E5:m=M.qr (M.face d):=by
  have:=Fintype.card_of_bijective hg
  rw[Fintype.card_coe] at this
  simpa[s,qr] using this
 rw[← E5]
 exact⟨hmd,fun k Xg hkm=>(Xw k Xg hkm).1⟩
lemma w5 (d:D) {i j : ℕ}
  (hi:i < M.qr (M.face d)) (hj:j < M.qr (M.face d)) :
  (M.φ ^ i) d=(M.φ ^ j) d ↔ i=j:=by
 constructor
 ·
  intro Wq
  have Xw:=(M.q5 d).2
  by_contra Ws
  rcases lt_or_gt_of_ne Ws with Xh | Zb
  ·
   have K9:(M.φ ^ (j - i)) d=d:=by
    apply (M.φ ^ i).injective
    rw[← m9,← pow_add,show i+(j - i)=j by omega]
    exact Wq.symm
   exact Xw (j - i) (by omega) (by omega) K9
  ·
   have K9:(M.φ ^ (i - j)) d=d:=by
    apply (M.φ ^ j).injective
    rw[← m9,← pow_add,show j+(i - j)=i by omega]
    exact Wq
   exact Xw (i - j) (by omega) (by omega) K9
 · rintro rfl;rfl
omit [Fintype D] in
lemma src_φ (d:D):M.src (M.φ d)=M.dst d:=by
 change M.src (M.σ (M.α d))=M.src (M.α d)
 exact M.src_σ (M.α d)
lemma v9 (B2:M.z4) (zl:M.zf) (Ym:3 ≤ M.V)
  (f:M.Face):3 ≤ M.qr f:=by
 induction f using Quotient.ind with
 | _ d =>
  change 3 ≤ M.qr (M.face d)
  have Xr:=M.u2 (M.face d)
  obtain⟨Xl,Xw⟩:=M.q5 d
  by_contra Xh
  have Xq:M.qr (M.face d)=1 ∨ M.qr (M.face d)=2:=by omega
  rcases Xq with h1 | h2
  ·
   rw[h1,pow_one] at Xl
   have:M.src d=M.dst d:=by rw[← M.src_φ d,Xl]
   exact zl.1 d this
  ·
   rw[h2,pow_two,m9] at Xl
   let d' := M.φ d
   have Zl:M.src d' = M.dst d:=M.src_φ d
   have Zz:M.dst d' = M.src d:=by
    rw[← M.src_φ d'];exact congrArg M.src Xl
   have pG:d' = M.α d :=
    zl.2 d' (M.α d) Zl (by simpa[dst,M.α_sq] using Zz)
   have Bg:M.σ (M.α d)=M.α d:=pG
   have hσd:M.σ d=d:=by
    have:M.φ (M.α d)=d:=pG ▸ Xl
    simpa[φ,M.α_sq] using this
   have k3 : ∀ {a b:M.Vert},M.graph.Walk a b →
     (a=M.src d ∨ a=M.dst d) → (b=M.src d ∨ b=M.dst d):=by
    intro a b w
    induction w with
    | nil=>exact id
    | @cons u z _ hadj _ ih =>
     intro hu;apply ih
     rcases hadj with ⟨_,e,heu,hez⟩
     rcases hu with rfl | rfl
     ·
      have Zk:e=d:=zg M.σ hσd ((qa M.σ d e).mp heu.symm)
      subst Zk;exact Or.inr hez.symm
     ·
      have Zk:e=M.α d:=zg M.σ Bg ((qa M.σ (M.α d) e).mp heu.symm)
      subst Zk;exact Or.inl (by simpa[dst,M.α_sq] using hez.symm)
   have Wx : ∀ v:M.Vert,v=M.src d ∨ v=M.dst d:=by
    intro v;obtain⟨w⟩:=B2.2 (M.src d) v;exact k3 w (Or.inl rfl)
   have uw:M.V ≤ 2:=by
    rw[V,qd]
    have Wr:(Finset.univ:Finset M.Vert) ⊆ ({M.src d,M.dst d}:Finset M.Vert):=by
     intro v _;simp[Wx v]
    have Yi:=Finset.card_le_card Wr
    have Zf:({M.src d,M.dst d}:Finset M.Vert).card ≤ 2:=Finset.card_le_two
    simpa[Vert] using Yi.trans Zf
   omega
lemma Dp (Xb:M.qj) (zl:M.zf)
  (Ym:3 ≤ M.V) (Yi : ∀ f:M.Face,M.qr f ≤ 3):M.q8:=by
 refine⟨Xb,zl,fun d => ?_⟩
 have vt:=M.v9 Xb.1 zl Ym (M.face d)
 have ww := Yi (M.face d)
 have Wq:M.qr (M.face d)=3:=by omega
 simpa[Wq] using (M.q5 d).1
lemma qn {A:Type} [Fintype A] (π : Equiv.Perm A) (t a b:A) :
  (qc π t).SameCycle (some a) (some b) ↔ π.SameCycle a b:=by
 have h1:=z3 (qc π t) none
  ⟨some a,Option.some_ne_none a⟩ ⟨some b,Option.some_ne_none b⟩
 rw[← h1]
 let e:{o:Option A // o≠none} ≃ A :=
  {
   toFun:=fun o=>o.1.get (Option.isSome_iff_ne_none.mpr o.2)
   invFun:=fun d=>⟨some d,Option.some_ne_none d⟩
   left_inv:=fun o=>by cases h:o.1 with
    | none=>exact (o.2 h).elim
    | some d=>apply Subtype.ext;simp[h]
   right_inv:=fun _ => rfl }
 have Ss : ∀ u:{o:Option A // o≠none},
   e (q9 (qc π t) none u) = π (e u):=by
  rintro⟨o,ho⟩
  cases o with
  | none=>exact (ho rfl).elim
  | some x=>by_cases h : π x=t <;> simp[e,q9,qc,h]
 have Xz : ∀ (n : ℕ) (u:{o:Option A // o≠none}),
   e (((q9 (qc π t) none) ^ n) u)=(π ^ n) (e u):=by
  intro n;induction n with
  | zero=>intro u;rfl
  | succ n ih=>intro u;rw[pow_succ',m9,Ss,ih,← m9,← pow_succ']
 rw[qb,qb]
 constructor
 · rintro⟨k,hk⟩;exact⟨k,by simpa[e] using (Xz k ⟨some a,Option.some_ne_none a⟩).symm.trans (congrArg e hk)⟩
 ·
  rintro⟨k,hk⟩
  refine⟨k,e.injective ?_⟩
  rw[Xz];exact hk
lemma q1 {A:Type} (π : Equiv.Perm A) (t:A) :
  (qc π t).SameCycle none (some t) :=
 ⟨1,by simp[qc]⟩
lemma eB {A:Type} [Fintype A] (π : Equiv.Perm A) (a b:A) :
  (J8 π).SameCycle (some a) (some b) ↔ π.SameCycle a b:=by
 have Xz : ∀ (n : ℕ) (x:A),((J8 π) ^ n) (some x)=some ((π ^ n) x):=by
  intro n;induction n with
  | zero=>intro x;rfl
  | succ n ih =>
   intro x
   rw[pow_succ',m9,ih,pow_succ',m9]
   rfl
 rw[qb,qb]
 constructor
 · rintro⟨k,hk⟩;rw[Xz] at hk;exact⟨k,Option.some.inj hk⟩
 · rintro⟨k,hk⟩;exact⟨k,by rw[Xz,hk]⟩
lemma Nj {A:Type} [Fintype A] (π : Equiv.Perm A) (a:A) :
  ¬ (J8 π).SameCycle none (some a):=by
 intro h
 have:=zg (J8 π) rfl h
 cases this
omit [Fintype D] in
lemma c4 (d:D) :
  (M.q0 d).φ = qc (qc M.φ d) (some d):=by
 apply Equiv.ext;intro o
 rcases o with _ | (_ | x)
 · simp[φ,q0,qc,J8]
 · simp[φ,q0,qc,J8]
 ·
  change (J8 (qc M.σ d)) (some (some (M.α x))) = _
  dsimp only[J8,qc]
  by_cases h:M.σ (M.α x)=d
  ·
   have hφ : M.φ x=d:=h
   simp[h,hφ]
  ·
   have hφ : M.φ x≠d:=h
   simp[h,hφ];rfl
lemma Cn (d:D):(M.q0 d).E=M.E+1:=by
 have h1:=M.H6
 have h2:=(M.q0 d).H6
 have E5:Fintype.card (Option (Option D))=Fintype.card D+2:=by simp
 omega
lemma aM (d:D):(M.q0 d).V=M.V+1:=by
 change qp (J8 (qc M.σ d))=qp M.σ + 1
 rw[zV,zc]
lemma Pq (d:D):(M.q0 d).F=M.F:=by
 change qp (M.q0 d).φ = qp M.φ
 rw[M.c4 d,zc,zc]
lemma cW (d:D) (Xb:M.qj) (zl:M.zf) :
  (M.q0 d).qj ∧
  (M.q0 d).zf ∧
  ∃ (ιV:M.Vert ↪ (M.q0 d).Vert) (ιF:M.Face ≃ (M.q0 d).Face),
   (∀ x:D,ιV (M.src x)=(M.q0 d).src (some (some x))) ∧
   (∀ u:M.Vert,ιV u≠(M.q0 d).src none) ∧
   (∀ u v:M.Vert,M.graph.Adj u v → (M.q0 d).graph.Adj (ιV u) (ιV v)) ∧
   (∀ u:M.Vert,(M.q0 d).graph.Adj ((M.q0 d).src none) (ιV u) ↔ u=M.src d) ∧
   (∀ x:D,ιF (M.face x)=(M.q0 d).face (some (some x))) ∧
   ((M.q0 d).face none = ιF (M.face d)) ∧
   ((M.q0 d).φ none=some (some d)) ∧
   (∀ f:M.Face,f≠M.face d → (M.q0 d).qr (ιF f)=M.qr f) ∧
   ((M.q0 d).qr (ιF (M.face d))=M.qr (M.face d)+2):=by
 have a4 : ∀ a b:D,(M.q0 d).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b:=by
  intro a b
  change (J8 (qc M.σ d)).SameCycle (some (some a)) (some (some b)) ↔ _
  rw[eB,qn]
 have F6:(M.q0 d).src (some none)=(M.q0 d).src (some (some d)):=by
  apply (qa _ _ _).mpr
  change (J8 (qc M.σ d)).SameCycle (some none) (some (some d))
  rw[eB]
  exact q1 M.σ d
 have X6 : ∀ o:Option D,(M.q0 d).src none≠(M.q0 d).src (some o):=by
  intro o h
  have Yo:=(qa _ _ _).mp h
  exact Nj (qc M.σ d) o Yo
 let ιV:M.Vert ↪ (M.q0 d).Vert :=
  {
   toFun:=fun u=>Quotient.liftOn u (fun x=>(M.q0 d).src (some (some x)))
    (fun a b Wu=>(qa _ _ _).mpr ((a4 a b).mpr Wu))
   inj' := fun u v h=>by
    induction u using Quotient.ind with
    | _ a =>
     induction v using Quotient.ind with
     | _ b=>exact (qa M.σ a b).mpr ((a4 a b).mp ((qa _ _ _).mp h)) }
 have T6 : ∀ x:D,ιV (M.src x)=(M.q0 d).src (some (some x)):=fun _ => rfl
 have tU : ∀ u:M.Vert,ιV u≠(M.q0 d).src none:=by
  intro u;induction u using Quotient.ind with | _ x=>exact (X6 (some x)).symm
 have w0 : ∀ u v:M.Vert,M.graph.Adj u v → (M.q0 d).graph.Adj (ιV u) (ιV v):=by
  rintro u v ⟨Ws,x,rfl,rfl⟩
  exact⟨fun h=>Ws (ιV.injective h),some (some x),rfl,rfl⟩
 have vV : ∀ u:M.Vert,(M.q0 d).graph.Adj ((M.q0 d).src none) (ιV u) ↔ u=M.src d:=by
  intro u
  constructor
  ·
   rintro⟨_,x,Xi,Yj⟩
   have ps:x=none:=zg (M.q0 d).σ rfl ((qa _ none x).mp Xi.symm)
   subst ps
   have Yu:(M.q0 d).dst none = ιV (M.src d):=by
    change (M.q0 d).src (some none)=(M.q0 d).src (some (some d))
    exact F6
   exact (ιV.injective (Yu.symm.trans Yj)).symm
  ·
   rintro rfl
   exact⟨(tU (M.src d)).symm,none,rfl,F6⟩
 have J2:(M.q0 d).z4:=by
  have:Nonempty (M.q0 d).Vert:=⟨(M.q0 d).src none⟩
  refine⟨⟨none⟩,⟨?_⟩⟩
  have J3 : ∀ v:(M.q0 d).Vert,v=(M.q0 d).src none ∨ ∃ u:M.Vert,v = ιV u:=by
   intro v;induction v using Quotient.ind with
   | _ o =>
    rcases o with _ | (_ | x)
    · exact Or.inl rfl
    · exact Or.inr ⟨M.src d,F6⟩
    · exact Or.inr ⟨M.src x,rfl⟩
  have a1 : ∀ v:(M.q0 d).Vert,
    (M.q0 d).graph.Reachable ((M.q0 d).src none) v:=by
   intro v
   rcases J3 v with rfl | ⟨u,rfl⟩
   · exact .rfl
   ·
    have h1:(M.q0 d).graph.Reachable ((M.q0 d).src none) (ιV (M.src d)) :=
     ((vV (M.src d)).mpr rfl).reachable
    let f:M.graph →g (M.q0 d).graph:=⟨ιV,fun h=>w0 _ _ h⟩
    exact h1.trans ((Xb.1.2 (M.src d) u).map f)
  intro a b
  exact (a1 a).symm.trans (a1 b)
 have Xm : (M.q0 d).qj:=by
  refine⟨J2,?_⟩
  have hV:=M.aM d
  have hF:=M.Pq d
  have hE:=M.Cn d
  have:=Xb.2
  omega
 have P1:(M.q0 d).zf:=by
  constructor
  ·
   intro o
   rcases o with _ | (_ | x)
   · exact X6 none
   · exact (X6 none).symm
   · intro h;exact zl.1 x (ιV.injective h)
  ·
   intro a b hs ht
   rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
   · rfl
   · exact (X6 none hs).elim
   · exact (X6 (some y) hs).elim
   · exact ((X6 none).symm hs).elim
   · rfl
   · exact (X6 (some (M.α y)) ht).elim
   · exact ((X6 (some x)).symm hs).elim
   · exact ((X6 (some (M.α x))).symm ht).elim
   ·
    have hx:M.src x=M.src y := ιV.injective hs
    have hy:M.dst x=M.dst y := ιV.injective ht
    exact congrArg (some ∘ some) (zl.2 x y hx hy)
 have pT : ∀ a b:D,(M.q0 d).φ.SameCycle (some (some a)) (some (some b)) ↔ M.φ.SameCycle a b:=by
  intro a b
  rw[M.c4 d,qn,qn]
 have r8:(M.q0 d).face none=(M.q0 d).face (some (some d)):=by
  apply (qa _ _ _).mpr
  rw[M.c4 d]
  exact q1 _ (some d)
 have jU:(M.q0 d).face (some none)=(M.q0 d).face (some (some d)):=by
  have h1:(M.q0 d).φ (some none)=none:=by simp[M.c4 d,qc]
  rw[← r8,← h1];exact ((M.q0 d).face_φ (some none)).symm
 let ιF:M.Face ≃ (M.q0 d).Face :=
  Equiv.ofBijective
   (fun f=>Quotient.liftOn f (fun x=>(M.q0 d).face (some (some x)))
    (fun a b Wu=>(qa _ _ _).mpr ((pT a b).mpr Wu)))
   ⟨fun f1 f2 h=>by
    induction f1 using Quotient.ind with
    | _ a =>
     induction f2 using Quotient.ind with
     | _ b=>exact (qa M.φ a b).mpr ((pT a b).mp ((qa _ _ _).mp h)),
   fun f=>by
    induction f using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact⟨M.face d,r8.symm⟩
     · exact⟨M.face d,jU.symm⟩
     · exact⟨M.face x,rfl⟩⟩
 have lJ : ∀ x:D,ιF (M.face x)=(M.q0 d).face (some (some x)):=fun _ => rfl
 have jQ : ∀ f:M.Face,f≠M.face d → (M.q0 d).qr (ιF f)=M.qr f:=by
  intro f hf
  let s1:=Finset.univ.filter fun x:D=>M.face x=f
  let s2:=Finset.univ.filter fun o:Option (Option D)=>(M.q0 d).face o = ιF f
  have Yn:s2=s1.image (fun x=>some (some x)):=by
   ext o
   simp only[s1,s2,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
   rcases o with _ | (_ | x)
   ·
    constructor
    · intro h;exact (hf (ιF.injective (h.symm.trans r8))).elim
    · rintro⟨_,_,h⟩;cases h
   ·
    constructor
    · intro h;exact (hf (ιF.injective (h.symm.trans jU))).elim
    · rintro⟨_,_,h⟩;cases h
   ·
    constructor
    · intro h;exact⟨x,ιF.injective h,rfl⟩
    · rintro⟨y,hy,h⟩;cases h;exact congrArg ιF hy
  dsimp only[qr]
  change s2.card=s1.card
  rw[Yn,Finset.card_image_of_injective _ (fun a b h=>Option.some.inj (Option.some.inj h))]
 have hH:(M.q0 d).qr (ιF (M.face d))=M.qr (M.face d)+2:=by
  let s1:=Finset.univ.filter fun x:D=>M.face x=M.face d
  let s2:=Finset.univ.filter fun o:Option (Option D)=>(M.q0 d).face o = ιF (M.face d)
  have Yn:s2=insert none (insert (some none) (s1.image (fun x=>some (some x)))):=by
   ext o
   simp only[s1,s2,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_image]
   rcases o with _ | (_ | x)
   · simp[r8,lJ]
   · simp[jU,lJ]
   ·
    constructor
    · intro h;right;right;exact⟨x,ιF.injective h,rfl⟩
    ·
     rintro (h | h | ⟨y,hy,h⟩)
     · cases h
     · cases h
     · cases h;exact congrArg ιF hy
  dsimp only[qr]
  change s2.card=s1.card+2
  rw[Yn,m8,m8,
   Finset.card_image_of_injective _ (fun a b h=>Option.some.inj (Option.some.inj h))]
  · simp
  · simp
 refine⟨Xm,P1,ιV,ιF,T6,tU,w0,vV,lJ,r8,
  by simp[M.c4 d,qc],jQ,hH⟩
lemma v8 (d:D) (j : ℕ) (hj:j < M.qr (M.face d)) :
  ((M.q0 d).φ ^ (j+1)) none=some (some ((M.φ ^ j) d)):=by
 induction j with
 | zero=>simp[M.c4 d,qc]
 | succ j ih =>
  rw[pow_succ',m9,ih (by omega),M.c4 d]
  have Xw:=(M.q5 d).2
  have Ws:M.φ ((M.φ ^ j) d)≠d:=by
   rw[← m9,← pow_succ']
   exact Xw (j+1) (by omega) hj
  simp[qc,Ws,pow_succ',m9]
omit [Fintype D] in
lemma u8 (qe qq:D) (Ws:qe≠qq) :
  (M.qg qe qq).φ =
   qc (qc M.φ qe) (some qq) * Equiv.swap none (some none):=by
 apply Equiv.ext;intro o
 rcases o with _ | (_ | x)
 · simp[φ,qg,qc,Ws]
 · simp[φ,qg,qc]
 ·
  change (qc (qc M.σ qe) (some qq)) (some (some (M.α x))) =
   (qc (qc M.φ qe) (some qq)) (some (some x))
  dsimp only[qc]
  by_cases h1:M.σ (M.α x)=qe
  ·
   have hφ : M.φ x=qe:=h1
   simp[h1,hφ]
  ·
   have hφ : M.φ x≠qe:=h1
   by_cases h2:M.σ (M.α x)=qq
   ·
    have hφ2:M.φ x=qq:=h2
    simp[h2,hφ2]
   ·
    have hφ2:M.φ x≠qq:=h2
    simp[h1,hφ,h2,hφ2];rfl
lemma sU (qe qq:D):(M.qg qe qq).E=M.E+1:=by
 have h1:=M.H6
 have h2:=(M.qg qe qq).H6
 have E5:Fintype.card (Option (Option D))=Fintype.card D+2:=by simp
 omega
lemma X5 (qe qq:D):(M.qg qe qq).V=M.V:=by
 change qp (qc (qc M.σ qe) (some qq))=qp M.σ
 rw[zc,zc]
lemma pQ (qe qq:D) (Ws:qe≠qq) (K4:M.face qe=M.face qq) :
  (M.qg qe qq).F=M.F+1:=by
 change qp (M.qg qe qq).φ = qp M.φ + 1
 rw[M.u8 qe qq Ws]
 let π := qc (qc M.φ qe) (some qq)
 have D1 : π.SameCycle none (some none):=by
  have h1 : π.SameCycle none (some (some qq)):=q1 _ (some qq)
  have h2 : π.SameCycle (some none) (some (some qe)):=by
   rw[qn]
   exact q1 M.φ qe
  have Xq : π.SameCycle (some (some qq)) (some (some qe)):=by
   rw[qn,qn]
   exact ((qa M.φ qe qq).mp K4).symm
  exact (h1.trans Xq).trans h2.symm
 have Yc:=zi π (by simp) D1
 have hπ : qp π = qp M.φ := by
  dsimp[π];rw[zc,zc]
 rw[← hπ]
 convert Yc.symm
lemma z0 (qe qq:D) (Xb:M.qj) (zl:M.zf)
  (K4:M.face qe=M.face qq) (Ws:qe≠qq)
  (N2:M.src qe≠M.src qq) (a0 : ¬ M.graph.Adj (M.src qe) (M.src qq))
  {k₁ : ℕ} (Ue:0 < k₁) (nF:k₁ < M.qr (M.face qe))
  (bJ:(M.φ ^ k₁) qe=qq) :
  (M.qg qe qq).qj ∧
  (M.qg qe qq).zf ∧
  ∃ (ιV:M.Vert ≃ (M.qg qe qq).Vert),
   (∀ x:D,ιV (M.src x)=(M.qg qe qq).src (some (some x))) ∧
   (ιV (M.src qe)=(M.qg qe qq).src (some none)) ∧
   (ιV (M.src qq)=(M.qg qe qq).src none) ∧
   (∀ u v:M.Vert,(M.qg qe qq).graph.Adj (ιV u) (ιV v) ↔
    M.graph.Adj u v ∨ (u=M.src qe ∧ v=M.src qq) ∨ (u=M.src qq ∧ v=M.src qe)) ∧
   ((M.qg qe qq).face none≠(M.qg qe qq).face (some none)) ∧
   ((M.qg qe qq).qr ((M.qg qe qq).face none)=k₁ + 1) ∧
   ((M.qg qe qq).qr ((M.qg qe qq).face (some none)) =
    M.qr (M.face qe) - k₁ + 1) ∧
   (∀ j,j < M.qr (M.face qe) - k₁ →
    ((M.qg qe qq).φ ^ (j+1)) (some none)=some (some ((M.φ ^ (k₁ + j)) qe))) ∧
   (∀ (w : ℕ → ℕ),
    (∑ f:(M.qg qe qq).Face,w ((M.qg qe qq).qr f)) +
     w (M.qr (M.face qe)) =
    (∑ f:M.Face,w (M.qr f)) +
     w (k₁ + 1)+w (M.qr (M.face qe) - k₁ + 1)):=by
 have a4 : ∀ a b:D,(M.qg qe qq).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b:=by
  intro a b
  change (qc (qc M.σ qe) (some qq)).SameCycle (some (some a)) (some (some b)) ↔ _
  rw[qn,qn]
 have J5:(M.qg qe qq).src none=(M.qg qe qq).src (some (some qq)) :=
  (qa _ _ _).mpr (q1 _ (some qq))
 have F6:(M.qg qe qq).src (some none)=(M.qg qe qq).src (some (some qe)):=by
  apply (qa _ _ _).mpr
  change (qc (qc M.σ qe) (some qq)).SameCycle (some none) (some (some qe))
  rw[qn]
  exact q1 M.σ qe
 let ιV:M.Vert ≃ (M.qg qe qq).Vert :=
  Equiv.ofBijective
   (fun u=>Quotient.liftOn u (fun x=>(M.qg qe qq).src (some (some x)))
    (fun a b Wu=>(qa _ _ _).mpr ((a4 a b).mpr Wu)))
   ⟨fun u v h=>by
    induction u using Quotient.ind with
    | _ a =>
     induction v using Quotient.ind with
     | _ b=>exact (qa M.σ a b).mpr ((a4 a b).mp ((qa _ _ _).mp h)),
   fun u=>by
    induction u using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact⟨M.src qq,J5.symm⟩
     · exact⟨M.src qe,F6.symm⟩
     · exact⟨M.src x,rfl⟩⟩
 have T6 : ∀ x:D,ιV (M.src x)=(M.qg qe qq).src (some (some x)):=fun _ => rfl
 have w0 : ∀ u v:M.Vert,(M.qg qe qq).graph.Adj (ιV u) (ιV v) ↔
   M.graph.Adj u v ∨ (u=M.src qe ∧ v=M.src qq) ∨ (u=M.src qq ∧ v=M.src qe):=by
  intro u v
  constructor
  ·
   rintro⟨Ze,o,ho1,ho2⟩
   rcases o with _ | (_ | x)
   ·
    right;right
    have h1:(M.qg qe qq).src none = ιV (M.src qq):=J5
    have h2:(M.qg qe qq).dst none = ιV (M.src qe):=F6
    exact⟨ιV.injective (h1.symm.trans ho1) |>.symm,ιV.injective (h2.symm.trans ho2) |>.symm⟩
   ·
    right;left
    have h1:(M.qg qe qq).src (some none) = ιV (M.src qe):=F6
    have h2:(M.qg qe qq).dst (some none) = ιV (M.src qq):=J5
    exact⟨ιV.injective (h1.symm.trans ho1) |>.symm,ιV.injective (h2.symm.trans ho2) |>.symm⟩
   ·
    left
    exact⟨fun h=>Ze (congrArg ιV h),x,ιV.injective ho1,ιV.injective ho2⟩
  ·
   rintro (⟨Ze,x,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
   · exact⟨fun h=>Ze (ιV.injective h),some (some x),rfl,rfl⟩
   · exact⟨fun h=>N2 (ιV.injective h),some none,F6,J5⟩
   · exact⟨fun h=>N2.symm (ιV.injective h),none,J5,F6⟩
 have J2:(M.qg qe qq).z4:=by
  have:Nonempty (M.qg qe qq).Vert:=⟨ιV (M.src qe)⟩
  refine⟨⟨none⟩,⟨?_⟩⟩
  intro a b
  obtain⟨u,rfl⟩ := ιV.surjective a
  obtain⟨v,rfl⟩ := ιV.surjective b
  let f:M.graph →g (M.qg qe qq).graph :=
   ⟨ιV,fun h=>(w0 _ _).mpr (Or.inl h)⟩
  exact (Xb.1.2 u v).map f
 have Xm : (M.qg qe qq).qj:=by
  refine⟨J2,?_⟩
  have hV:=M.X5 qe qq
  have hF:=M.pQ qe qq Ws K4
  have hE:=M.sU qe qq
  have:=Xb.2
  omega
 have P1:(M.qg qe qq).zf:=by
  constructor
  ·
   intro o
   rcases o with _ | (_ | x)
   · intro h;exact N2.symm (ιV.injective (J5.symm.trans (h.trans F6)))
   · intro h;exact N2 (ιV.injective (F6.symm.trans (h.trans J5)))
   · intro h;exact zl.1 x (ιV.injective h)
  ·
   intro a b hs ht
   rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
   · rfl
   · exact (N2.symm (ιV.injective (J5.symm.trans (hs.trans F6)))).elim
   ·
    exfalso;apply a0;apply SimpleGraph.Adj.symm
    exact⟨N2.symm,y,(ιV.injective (J5.symm.trans hs)).symm,
     (ιV.injective (F6.symm.trans ht)).symm⟩
   · exact (N2 (ιV.injective (F6.symm.trans (hs.trans J5)))).elim
   · rfl
   ·
    exfalso;apply a0
    exact⟨N2,y,(ιV.injective (F6.symm.trans hs)).symm,
     (ιV.injective (J5.symm.trans ht)).symm⟩
   ·
    exfalso;apply a0;apply SimpleGraph.Adj.symm
    exact⟨N2.symm,x,ιV.injective (hs.trans J5),
     ιV.injective (show ιV (M.dst x) = ιV (M.src qe) from ht.trans F6)⟩
   ·
    exfalso;apply a0
    exact⟨N2,x,ιV.injective (hs.trans F6),
     ιV.injective (show ιV (M.dst x) = ιV (M.src qq) from ht.trans J5)⟩
   · exact congrArg (some ∘ some) (zl.2 x y (ιV.injective hs) (ιV.injective ht))
 let L:=M.qr (M.face qe)
 let φ' := (M.qg qe qq).φ
 have Y0 : ∀ x:D,φ' (some (some x)) =
   if M.φ x=qe then some none else if M.φ x=qq then none else some (some (M.φ x)):=by
  intro x
  rw[show φ' = qc (qc M.φ qe) (some qq) * Equiv.swap none (some none) from
   M.u8 qe qq Ws]
  have wq:Equiv.swap (none:Option (Option D)) (some none) (some (some x))=some (some x) :=
   m7 (by simp) (by simp)
  rw[m9,wq]
  dsimp only[qc]
  by_cases h1:M.φ x=qe
  · simp[h1]
  · by_cases h2:M.φ x=qq <;> simp[h1,h2,Ws.symm]
 have Rt : φ' none=some (some qe):=by
  rw[show φ' = _ from M.u8 qe qq Ws];simp[qc,Ws]
 have zC : φ' (some none)=some (some qq):=by
  rw[show φ' = _ from M.u8 qe qq Ws];simp[qc]
 have Xl:=(M.q5 qe).1
 have Xw:=(M.q5 qe).2
 have aJ : ∀ j,j < k₁ → (φ' ^ (j+1)) none=some (some ((M.φ ^ j) qe)):=by
  intro j
  induction j with
  | zero=>intro _;simpa using Rt
  | succ j ih =>
   intro hj
   rw[pow_succ',m9,ih (by omega),Y0]
   have Wt:M.φ ((M.φ ^ j) qe)≠qe:=by
    rw[← m9,← pow_succ'];exact Xw (j+1) (by omega) (by omega)
   have Ww:M.φ ((M.φ ^ j) qe)≠qq:=by
    rw[← m9,← pow_succ',← bJ]
    intro Wq;have:=(M.w5 qe (by omega) nF).mp Wq;omega
   simp[Wt,Ww,pow_succ',m9]
 have uS:(φ' ^ (k₁ + 1)) none=none:=by
  rw[pow_succ',m9]
  have L0:=aJ (k₁ - 1) (by omega)
  rw[show k₁ - 1+1=k₁ by omega] at L0
  rw[L0,Y0]
  have wv:M.φ ((M.φ ^ (k₁ - 1)) qe)=qq:=by
   rw[← m9,← pow_succ',show k₁ - 1+1=k₁ by omega];exact bJ
  simp[wv,Ws.symm]
 have Pc : ∀ j,0 < j → j < k₁ + 1 → (φ' ^ j) none≠none:=by
  intro j vd hjl
  have:=aJ (j - 1) (by omega)
  rw[show j - 1+1=j by omega] at this
  rw[this];simp
 have qB:(M.qg qe qq).qr ((M.qg qe qq).face none)=k₁ + 1:=by
  obtain⟨hp,hm⟩:=(M.qg qe qq).q5 none
  have Xr:=(M.qg qe qq).u2 ((M.qg qe qq).face none)
  by_contra Ze
  rcases lt_or_gt_of_ne Ze with Xh | Zb
  · exact Pc _ Xr Xh hp
  · exact hm (k₁ + 1) (by omega) Zb uS
 have bX : ∀ j,j < L - k₁ → (φ' ^ (j+1)) (some none)=some (some ((M.φ ^ (k₁ + j)) qe)):=by
  intro j
  induction j with
  | zero=>intro _;simpa[bJ] using zC
  | succ j ih =>
   intro hj
   rw[pow_succ',m9,ih (by omega),Y0]
   have Wt:M.φ ((M.φ ^ (k₁ + j)) qe)≠qe:=by
    rw[← m9,← pow_succ'];exact Xw (k₁ + j+1) (by omega) (by omega)
   have Ww:M.φ ((M.φ ^ (k₁ + j)) qe)≠qq:=by
    rw[← m9,← pow_succ',← bJ]
    intro Wq;have:=(M.w5 qe (by omega) nF).mp Wq;omega
   rw[if_neg Wt,if_neg Ww]
   congr 2;rw[← m9,← pow_succ',show k₁ + j+1=k₁ + (j+1) by omega]
 have Gf:(φ' ^ (L - k₁ + 1)) (some none)=some none:=by
  rw[pow_succ',m9]
  have L0:=bX (L - k₁ - 1) (by omega)
  rw[show L - k₁ - 1+1=L - k₁ by omega] at L0
  rw[L0,Y0]
  have wv:M.φ ((M.φ ^ (k₁ + (L - k₁ - 1))) qe)=qe:=by
   rw[← m9,← pow_succ',show k₁ + (L - k₁ - 1)+1=L by omega];exact Xl
  simp[wv]
 have Tu : ∀ j,0 < j → j < L - k₁ + 1 → (φ' ^ j) (some none)≠some none:=by
  intro j vd hjl
  have:=bX (j - 1) (by omega)
  rw[show j - 1+1=j by omega] at this
  rw[this];simp
 have nU:(M.qg qe qq).qr ((M.qg qe qq).face (some none))=L - k₁ + 1:=by
  obtain⟨hp,hm⟩:=(M.qg qe qq).q5 (some none)
  have Xr:=(M.qg qe qq).u2 ((M.qg qe qq).face (some none))
  by_contra Ze
  rcases lt_or_gt_of_ne Ze with Xh | Zb
  · exact Tu _ Xr Xh hp
  · exact hm (L - k₁ + 1) (by omega) Zb Gf
 have sT:(M.qg qe qq).face none≠(M.qg qe qq).face (some none):=by
  intro Wq
  obtain⟨m,_,hm⟩:=q2 φ' ((qa φ' _ _).mp Wq)
  have Xc : ∀ q : ℕ,(φ' ^ ((k₁ + 1) * q)) none=none:=by
   intro q;induction q with
   | zero=>simp
   | succ q ih=>rw[Nat.mul_succ,pow_add,m9,uS,ih]
  have Wy:(φ' ^ (m % (k₁ + 1))) none=some none:=by
   rw[← hm]
   conv_rhs=>rw[← Nat.div_add_mod m (k₁ + 1),add_comm,pow_add,m9,Xc]
  by_cases h0:m % (k₁ + 1)=0
  · simp[h0] at Wy
  ·
   have Xh:=Nat.mod_lt m (by omega:0 < k₁ + 1)
   have hs:=aJ (m % (k₁ + 1) - 1) (by omega)
   rw[show m % (k₁ + 1) - 1+1=m % (k₁ + 1) by omega,Wy] at hs
   cases hs
 have e0 : ∀ x:D,M.face x≠M.face qe →
   ∀ n : ℕ,(φ' ^ n) (some (some x))=some (some ((M.φ ^ n) x)):=by
  intro x hx n
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw[pow_succ',m9,ih,Y0]
   have Wt:M.φ ((M.φ ^ n) x)≠qe:=by
    intro h;apply hx
    have h1:=congrArg M.face h
    rw[M.face_φ] at h1
    exact (q6 M.φ n x).symm.trans h1
   have Ww:M.φ ((M.φ ^ n) x)≠qq:=by
    intro h;apply hx
    have h1:=(congrArg M.face h).trans K4.symm
    rw[M.face_φ] at h1
    exact (q6 M.φ n x).symm.trans h1
   simp[Wt,Ww,pow_succ',m9]
 have dU : ∀ x y:D,M.face x≠M.face qe →
   (φ'.SameCycle (some (some x)) (some (some y)) ↔ M.φ.SameCycle x y):=by
  intro x y hx
  rw[qb,qb]
  constructor
  · rintro⟨n,hn⟩;rw[e0 x hx n] at hn;exact⟨n,Option.some.inj (Option.some.inj hn)⟩
  · rintro⟨n,hn⟩;exact⟨n,by rw[e0 x hx n,hn]⟩
 have Eo : ∀ x:D,M.face x≠M.face qe →
   (M.qg qe qq).face (some (some x))≠(M.qg qe qq).face none ∧
   (M.qg qe qq).face (some (some x))≠(M.qg qe qq).face (some none):=by
  intro x hx
  constructor
  ·
   intro Wq
   obtain⟨n,_,hn⟩:=q2 φ' ((qa φ' _ _).mp Wq)
   rw[e0 x hx n] at hn;cases hn
  ·
   intro Wq
   obtain⟨n,_,hn⟩:=q2 φ' ((qa φ' _ _).mp Wq)
   rw[e0 x hx n] at hn;cases hn
 have Cg : ∀ x:D,M.face x=M.face qe →
   (M.qg qe qq).face (some (some x))=(M.qg qe qq).face none ∨
   (M.qg qe qq).face (some (some x))=(M.qg qe qq).face (some none):=by
  intro x hx
  have D1:M.φ.SameCycle qe x:=((qa M.φ x qe).mp hx).symm
  obtain⟨m,_,hm⟩:=q2 M.φ D1
  have Xc : ∀ q : ℕ,(M.φ ^ (L * q)) qe=qe:=by
   intro q;induction q with
   | zero=>simp
   | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Xl,ih]
  have Wy:(M.φ ^ (m % L)) qe=x:=by
   rw[← hm]
   conv_rhs=>rw[← Nat.div_add_mod m L,add_comm,pow_add,m9,Xc]
  have Xh:m % L < L:=Nat.mod_lt m (M.u2 (M.face qe))
  by_cases hk:m % L < k₁
  ·
   left
   have h1:=aJ (m % L) hk
   rw[Wy] at h1
   rw[← h1];exact q6 φ' (m % L+1) none
  ·
   right
   have h1:=bX (m % L - k₁) (by omega)
   rw[show k₁ + (m % L - k₁)=m % L by omega,Wy] at h1
   rw[← h1];exact q6 φ' (m % L - k₁ + 1) (some none)
 let fA:=(M.qg qe qq).face none
 let fB:=(M.qg qe qq).face (some none)
 have s5 : ∀ f:{f:M.Face // f≠M.face qe},M.face f.1.out≠M.face qe:=fun f=>by
  simpa[face,zb] using f.2
 let eF:{f:M.Face // f≠M.face qe} ≃
   {f' : (M.qg qe qq).Face // f' ≠ fA ∧ f' ≠ fB} :=
  Equiv.ofBijective
   (fun f=>⟨(M.qg qe qq).face (some (some f.1.out)),Eo f.1.out (s5 f)⟩)
   ⟨by
    intro f1 f2 h
    apply Subtype.ext
    have Yo:=(dU f1.1.out f2.1.out (s5 f1)).mp
     ((qa φ' _ _).mp (congrArg Subtype.val h))
    have h1:M.face f1.1.out=f1.1:=Quotient.out_eq f1.1
    have h2:M.face f2.1.out=f2.1:=Quotient.out_eq f2.1
    rw[← h1,← h2]
    exact (qa M.φ _ _).mpr Yo,
   by
    rintro⟨f',hfA,hfB⟩
    induction f' using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact (hfA rfl).elim
     · exact (hfB rfl).elim
     ·
      have hx:M.face x≠M.face qe:=fun h=>by
       rcases Cg x h with h1 | h2
       · exact hfA h1
       · exact hfB h2
      refine⟨⟨M.face x,hx⟩,Subtype.ext ?_⟩
      have D1:M.φ.SameCycle (M.face x).out x :=
       (qa M.φ _ _).mp (Quotient.out_eq (M.face x))
      exact (qa φ' _ _).mpr ((dU _ x (s5 ⟨M.face x,hx⟩)).mpr D1)⟩
 have Ll : ∀ f:{f:M.Face // f≠M.face qe},
   (M.qg qe qq).qr (eF f).1=M.qr f.1:=by
  intro f
  have xd:M.face f.1.out=f.1:=Quotient.out_eq f.1
  let s1:=Finset.univ.filter fun y:D=>M.face y=f.1
  let s2:=Finset.univ.filter fun o:Option (Option D)=>(M.qg qe qq).face o=(eF f).1
  have Yn:s2=s1.image (fun y=>some (some y)):=by
   ext o
   simp only[s1,s2,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
   rcases o with _ | (_ | y)
   ·
    constructor
    · intro h;exact ((eF f).2.1 h.symm).elim
    · rintro⟨_,_,h⟩;cases h
   ·
    constructor
    · intro h;exact ((eF f).2.2 h.symm).elim
    · rintro⟨_,_,h⟩;cases h
   ·
    constructor
    ·
     intro h
     have Yo:=(dU f.1.out y (s5 f)).mp ((qa φ' _ _).mp h.symm)
     exact⟨y,((qa M.φ _ _).mpr Yo.symm).trans xd,rfl⟩
    ·
     rintro⟨z,hz,h⟩;cases h
     have Yo:M.φ.SameCycle f.1.out y :=
      (qa M.φ _ _).mp (xd.trans hz.symm)
     exact ((qa φ' _ _).mpr ((dU f.1.out y (s5 f)).mpr Yo)).symm
  dsimp only[qr]
  change s2.card=s1.card
  rw[Yn,Finset.card_image_of_injective _ (fun a b h=>Option.some.inj (Option.some.inj h))]
 have va : ∀ (w : ℕ → ℕ),
   (∑ f:(M.qg qe qq).Face,w ((M.qg qe qq).qr f)) +
    w (M.qr (M.face qe)) =
   (∑ f:M.Face,w (M.qr f)) +
    w (k₁ + 1)+w (M.qr (M.face qe) - k₁ + 1):=by
  intro w
  have Gb : ∑ f:M.Face,w (M.qr f) =
    w (M.qr (M.face qe)) +
    ∑ f:{f:M.Face // f≠M.face qe},w (M.qr f.1):=by
   rw[← Finset.add_sum_erase Finset.univ (fun f=>w (M.qr f)) (Finset.mem_univ (M.face qe))]
   congr 1
   rw[Finset.sum_subtype (Finset.univ.erase (M.face qe))
    (p:=fun f=>f≠M.face qe) (fun x=>by simp)]
  have Ro : ∑ f' : (M.qg qe qq).Face,w ((M.qg qe qq).qr f') =
    w ((M.qg qe qq).qr fA)+w ((M.qg qe qq).qr fB) +
    ∑ f' : {f' : (M.qg qe qq).Face // f' ≠ fA ∧ f' ≠ fB},
     w ((M.qg qe qq).qr f'.1):=by
   have Dj:fB ∈ (Finset.univ:Finset (M.qg qe qq).Face).erase fA :=
    Finset.mem_erase.mpr ⟨sT.symm,Finset.mem_univ fB⟩
   rw[← Finset.add_sum_erase Finset.univ (fun f' => w ((M.qg qe qq).qr f')) (Finset.mem_univ fA),
    ← Finset.add_sum_erase _ (fun f' => w ((M.qg qe qq).qr f')) Dj,← add_assoc]
   congr 1
   rw[Finset.sum_subtype ((Finset.univ.erase fA).erase fB)
    (p:=fun f' => f' ≠ fA ∧ f' ≠ fB) (fun x=>by simp[and_comm])]
  have Bx : ∑ f' : {f' : (M.qg qe qq).Face // f' ≠ fA ∧ f' ≠ fB},
     w ((M.qg qe qq).qr f'.1) =
    ∑ f:{f:M.Face // f≠M.face qe},w (M.qr f.1):=by
   rw[← Equiv.sum_comp eF]
   exact Finset.sum_congr rfl (fun f _ => by rw[Ll f])
  rw[Gb,Ro,Bx]
  dsimp only[fA,fB]
  rw[qB,nU]
  dsimp only[L]
  omega
 refine⟨Xm,P1,ιV,T6,F6.symm,J5.symm,w0,sT,qB,nU,bX,va⟩
end
end DartMap
namespace Triangulate
noncomputable section
open scoped Classical
open PermCycles DartMap
theorem dB {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (Ym:3 ≤ M.V) :
  ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
   M'.qj ∧ M'.zf ∧
   ∃ (e:M.Vert ≃ M'.Vert),∀ u v:M.Vert,M.graph.Adj u v ↔ M'.graph.Adj (e u) (e v):=by
 generalize hk:Fintype.card D=k
 induction k using Nat.strong_induction_on generalizing D with
 | h k ih =>
  by_cases zl:M.zf
  · exact⟨D,inferInstance,M,Xb,zl,Equiv.refl _,fun _ _ => Iff.rfl⟩
  ·
   have Mp : ∃ d:D,M.src d=M.dst d ∨
     ∃ e:D,e≠d ∧ e≠M.α d ∧ M.src e=M.src d ∧ M.dst e=M.dst d:=by
    by_contra hno
    push Not at hno
    apply zl
    refine⟨fun d=>(hno d).1,fun qe qq hs ht => ?_⟩
    by_contra Ws
    by_cases hα : qq=M.α qe
    · exact (hno qe).1 (hs.trans (by rw[hα];rfl))
    · exact (hno qe).2 qq (Ne.symm Ws) hα hs.symm ht.symm
   obtain⟨d,hkeep⟩:=Mp
   obtain⟨D7,ι,_,W1⟩:=M.kG d Xb hkeep (by omega)
   have mM:Fintype.card {x:D // x≠d ∧ x≠M.α d} < k:=by
    have:=M.bK d;omega
   have f6:3 ≤ (M.qw d).V:=by
    rw[DartMap.V,qd,Fintype.card_congr ι]
    rw[DartMap.V,qd] at Ym
    exact Ym
   obtain⟨D',xo,M',Xm,P1,e',he'⟩ :=
    ih _ mM (M.qw d) D7 f6 rfl
   refine⟨D',xo,M',Xm,P1,ι.symm.trans e',fun u v => ?_⟩
   change M.graph.Adj u v ↔ M'.graph.Adj (e' (ι.symm u)) (e' (ι.symm v))
   rw[← he' (ι.symm u) (ι.symm v),W1 (ι.symm u) (ι.symm v),
    ι.apply_symm_apply,ι.apply_symm_apply]
def zj (L : ℕ) : ℕ := if L ≤ 3 then 0 else 3 ^ (L - 3)
def A4 {D:Type} [Fintype D] (M:DartMap D) : ℕ :=
 ∑ f:M.Face,zj (M.qr f)
lemma qM {D:Type} [Fintype D] (M:DartMap D) (d:D)
  (ιF:M.Face ≃ (M.q0 d).Face)
  (jQ : ∀ f:M.Face,f≠M.face d → (M.q0 d).qr (ιF f)=M.qr f)
  (hH:(M.q0 d).qr (ιF (M.face d))=M.qr (M.face d)+2)
  (w : ℕ → ℕ) :
  (∑ f' : (M.q0 d).Face,w ((M.q0 d).qr f'))+w (M.qr (M.face d)) =
   (∑ f:M.Face,w (M.qr f))+w (M.qr (M.face d)+2):=by
 rw[← Equiv.sum_comp ιF]
 rw[← Finset.add_sum_erase Finset.univ (fun f=>w ((M.q0 d).qr (ιF f)))
  (Finset.mem_univ (M.face d))]
 rw[← Finset.add_sum_erase Finset.univ (fun f=>w (M.qr f))
  (Finset.mem_univ (M.face d))]
 have Pr : ∑ f ∈ Finset.univ.erase (M.face d),w ((M.q0 d).qr (ιF f)) =
   ∑ f ∈ Finset.univ.erase (M.face d),w (M.qr f) :=
  Finset.sum_congr rfl fun f hf=>by rw[jQ f (Finset.mem_erase.mp hf).1]
 rw[hH,Pr]
 omega
theorem Sd {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (Ym:3 ≤ M.V) :
  ∃ (D' : Type) (_ : Fintype D') (T:DartMap D'),
   T.q8 ∧
   ∃ (ι : M.Vert ↪ T.Vert),∀ u v:M.Vert,M.graph.Adj u v → T.graph.Adj (ι u) (ι v):=by
 generalize hp:A4 M=P
 induction P using Nat.strong_induction_on generalizing D with
 | h P ih =>
  by_cases Wx : ∀ f:M.Face,M.qr f ≤ 3
  ·
   exact⟨D,inferInstance,M,M.Dp Xb zl Ym Wx,
    Function.Embedding.refl _,fun _ _ h=>h⟩
  ·
   push Not at Wx
   obtain⟨b0,Bv⟩:=Wx
   have Hp : ∃ qk:D,M.face qk=b0:=by
    induction b0 using Quotient.ind with | _ x=>exact⟨x,rfl⟩
   obtain⟨qk,e1⟩:=Hp
   let L:=M.qr b0
   have rh:4 ≤ L:=Bv
   suffices zs : ∃ (A7:Type) (_ : Fintype A7) (qh:DartMap A7),
     qh.qj ∧ qh.zf ∧ 3 ≤ qh.V ∧ A4 qh < A4 M ∧
     ∃ (zt:M.Vert ↪ qh.Vert),∀ u v:M.Vert,M.graph.Adj u v → qh.graph.Adj (zt u) (zt v) by
    obtain⟨A7,Qu,qh,D7,H0,f6,fL,zt,Qt⟩:=zs
    obtain⟨D',xo,T,hT,ze,Ag⟩:=ih (A4 qh) (by omega) qh D7 H0 f6 rfl
    exact⟨D',xo,T,hT,zt.trans ze,fun u v h=>Ag _ _ (Qt u v h)⟩
   by_cases hL6:6 ≤ L
   ·
    have Bt : ∃ d' : D,M.face d' = b0 ∧ M.src d' ≠ M.src ((M.φ ^ 3) d'):=by
     by_cases h03:M.src qk≠M.src ((M.φ ^ 3) qk)
     · exact⟨qk,e1,h03⟩
     ·
      push Not at h03
      refine⟨M.φ qk,(M.face_φ qk).trans e1,?_⟩
      intro xe
      have Xp:M.src qk=M.src ((M.φ ^ 3) qk):=h03
      have Yu:M.dst qk=M.dst ((M.φ ^ 3) qk):=by
       rw[← M.src_φ qk,← M.src_φ ((M.φ ^ 3) qk)]
       have Wq:M.φ ((M.φ ^ 3) qk)=(M.φ ^ 3) (M.φ qk):=by
        rw[← m9,← pow_succ',← m9,← pow_succ]
       rw[Wq];exact xe
      have kS:qk=(M.φ ^ 3) qk:=zl.2 qk ((M.φ ^ 3) qk) Xp Yu
      have rr:=(M.w5 qk (i:=0) (j:=3) (by rw[e1];omega)
       (by rw[e1];omega)).mp (by simpa using kS)
      omega
    obtain⟨d',r6,Cq⟩:=Bt
    have yq : M.qr (M.face d')=L:=by rw[r6]
    let qh:=M.q0 d'
    obtain⟨D7,H0,C9,c3,S6,Y5,v5,x5,
     hZ,r4,_,eZ,x4⟩:=M.cW d' Xb zl
    have fL:A4 qh+zj L=A4 M+zj (L+2):=by
     simpa[A4,yq] using qM M d' c3 eZ x4 zj
    let qq:Option (Option D):=some (some ((M.φ ^ 3) d'))
    have mT:qh.face none=qh.face qq:=by
     rw[r4,← hZ ((M.φ ^ 3) d')]
     exact congrArg c3 (q6 M.φ 3 d').symm
    have w3:(qh.φ ^ 4) none=qq:=M.v8 d' 3 (by omega)
    have yC:qh.src none≠qh.src qq:=by
     rw[← S6];exact (Y5 _).symm
    have Gz : ¬ qh.graph.Adj (qh.src none) (qh.src qq):=by
     rw[← S6,x5];exact Cq.symm
    have a3:qh.qr (qh.face none)=L+2:=by
     rw[r4,x4,yq]
    let qi:=qh.qg none qq
    obtain⟨E6,H7,D3,_,_,_,p6,_,_,_,_,lP⟩ :=
     qh.z0 none qq D7 H0 mT (by simp[qq]) yC Gz
      (k₁ := 4) (by omega) (by rw[a3];omega) w3
    have Ht:A4 qi+zj (L+2) =
      A4 qh+zj 5+zj (L - 1):=by
     have h:=lP zj
     rw[a3,show L+2 - 4+1=L - 1 by omega] at h
     exact h
    have uE:zj 5+zj (L - 1) < zj L:=by
     have rx:zj 5=9:=by decide
     have po:zj (L - 1)=3 ^ (L - 4):=by
      simp[zj,show ¬ (L - 1 ≤ 3) by omega,show L - 1 - 3=L - 4 by omega]
     have rz:zj L=3 ^ (L - 3):=by
      simp[zj,show ¬ (L ≤ 3) by omega]
     have rc:3 ^ (L - 3)=3 * 3 ^ (L - 4):=by
      rw[show L - 3=(L - 4)+1 by omega,pow_succ,mul_comm]
     have pq:9 ≤ 3 ^ (L - 4):=by
      calc
       9=3 ^ 2:=by norm_num
       _ ≤ 3 ^ (L - 4):=Nat.pow_le_pow_right (by omega) (by omega)
     omega
    have wJ:3 ≤ qi.V:=by
     rw[qh.X5,M.aM];omega
    exact⟨_,inferInstance,qi,E6,H7,wJ,by omega,
     C9.trans D3.toEmbedding,
     fun u v Wz=>(p6 _ _).mpr (Or.inl (v5 u v Wz))⟩
   ·
    have wg:L=4 ∨ L=5:=by omega
    by_cases hrep : ∃ i : ℕ,i < L ∧ M.src ((M.φ ^ i) qk)=M.src ((M.φ ^ (i+2)) qk)
    ·
     obtain⟨i,_,hi⟩:=hrep
     let d' := (M.φ ^ i) qk
     have r6:M.face d' = b0:=(q6 M.φ i qk).trans e1
     have yq : M.qr (M.face d')=L:=by rw[r6]
     have mZ:M.src d' = M.src ((M.φ ^ 2) d'):=by
      rw[add_comm,pow_add,m9] at hi
      exact hi
     let y:=M.φ d'
     let z:=(M.φ ^ 2) d'
     let u:=(M.φ ^ 3) d'
     have wK:y=M.α d' := by
      apply zl.2
      · exact M.src_φ d'
      ·
       change M.dst (M.φ d')=M.src (M.α (M.α d'))
       rw[M.α_sq,← M.src_φ (M.φ d')]
       have h2:M.φ (M.φ d')=(M.φ ^ 2) d' := by simp[pow_succ,m9]
       rw[h2];exact mZ.symm
     have hσy:M.σ y=y:=by
      have:M.φ d' = M.σ (M.α d'):=rfl
      rw[← wK] at this
      exact this.symm
     have qK : ∀ w:D,M.src w=M.src y → w=y:=fun w hw =>
      zg M.σ hσy ((qa M.σ y w).mp hw.symm)
     have kN:M.face y=b0:=(M.face_φ d').trans r6
     have yF:M.face u=b0:=(q6 M.φ 3 d').trans r6
     have Rn:M.face y=M.face u:=kN.trans yF.symm
     have Pk:(M.φ ^ 2) y=u:=by
      dsimp[y,u];rw[← m9,← pow_succ]
     have sD:y≠u:=by
      intro h
      have ws:=(M.w5 d' (i:=1) (j:=3) (by rw[yq];omega)
       (by rw[yq];omega)).mp (by simpa[y,u] using h)
      omega
     have Ez:M.src y≠M.src u:=fun h=>sD (qK u h.symm).symm
     have Ew : ¬ M.graph.Adj (M.src y) (M.src u):=by
      rintro⟨_,w,hws,hwt⟩
      have ul:w=y:=qK w hws
      subst ul
      have xW:M.dst y=M.src z:=by
       rw[wK,dst,M.α_sq];exact mZ
      have Hd:M.dst z=M.src u:=by
       rw[← M.src_φ z];rfl
      exact zl.1 z (xW.symm.trans (hwt.trans Hd.symm))
     let qh:=M.qg y u
     obtain⟨D7,H0,C9,_,_,_,v5,_,_,_,_,Hm⟩ :=
      M.z0 y u Xb zl Rn sD Ez Ew
       (k₁ := 2) (by omega) (by rw[kN];omega) Pk
     have fL:A4 qh+zj L=A4 M+zj 3+zj (L - 1):=by
      have h:=Hm zj
      rw[kN] at h
      change A4 qh+zj L=A4 M+zj 3+zj (L - 2+1) at h
      rw[show L - 2+1=L - 1 by omega] at h
      exact h
     have uE:zj 3+zj (L - 1) < zj L:=by
      rcases wg with hL | hL <;> simp[hL,zj]
     have f6:3 ≤ qh.V:=by rw[M.X5];omega
     exact⟨_,inferInstance,qh,D7,H0,f6,by omega,
      C9.toEmbedding,fun a b Wu=>(v5 a b).mpr (Or.inl Wu)⟩
    ·
     push Not at hrep
     let v : ℕ → M.Vert:=fun j=>M.src ((M.φ ^ j) qk)
     have Xl:(M.φ ^ L) qk=qk:=by
      simpa[L,e1] using (M.q5 qk).1
     have eJ : ∀ j : ℕ,v j≠v (j+1):=by
      intro j
      have Yu:M.dst ((M.φ ^ j) qk)=v (j+1):=by
       rw[← M.src_φ ((M.φ ^ j) qk)];simp[v,pow_succ',m9]
      rw[← Yu];exact zl.1 _
     have kx:v 0≠v 1:=eJ 0
     have kv:v 1≠v 2:=eJ 1
     have mv:v 2≠v 3:=eJ 2
     have ja:v 0≠v 2:=hrep 0 (by omega)
     have mw:v 1≠v 3:=hrep 1 (by omega)
     have ji:v 0≠v 3:=by
      rcases wg with hL | hL
      ·
       have wy:v 4=v 0:=by simp[v,← hL,Xl]
       rw[← wy];exact (eJ 3).symm
      ·
       have rf:v 5=v 0:=by simp[v,← hL,Xl]
       rw[← rf];exact (hrep 3 (by omega)).symm
     let qh:=M.q0 qk
     obtain⟨D7,H0,C9,c3,S6,Y5,v5,x5,
      hZ,r4,_,eZ,x4⟩:=M.cW qk Xb zl
     have un:M.qr (M.face qk)=L:=by rw[e1]
     have fL:A4 qh+zj L=A4 M+zj (L+2):=by
      simpa[A4,un] using qM M qk c3 eZ x4 zj
     have a3:qh.qr (qh.face none)=L+2:=by rw[r4,x4,un]
     have w3 : ∀ j,j < L → (qh.φ ^ (j+1)) none=some (some ((M.φ ^ j) qk)) :=
      fun j hj=>M.v8 qk j (by omega)
     let Q4:Option (Option D):=some (some ((M.φ ^ 1) qk))
     have mT:qh.face none=qh.face Q4:=by
      rw[r4,← hZ]
      exact congrArg c3 (q6 M.φ 1 qk).symm
     let qi:=qh.qg none Q4
     obtain⟨E6,H7,D3,rM,Kr,_,p6,_,_,Jw,nG,lP⟩ :=
      qh.z0 none Q4 D7 H0 mT (by simp[Q4])
       (by rw[← S6];exact (Y5 _).symm)
       (by rw[← S6,x5];exact kx.symm)
       (k₁ := 2) (by omega) (by rw[a3];omega) (w3 1 (by omega))
     have dE:qi.qr (qi.face (some none))=L+1:=by
      rw[Jw,a3];omega
     have Ht:A4 qi+zj (L+2) =
       A4 qh+zj 3+zj (L+1):=by
      have h:=lP zj
      rw[a3] at h
      simpa[A4,show L+2 - 2+1=L+1 by omega] using h
     let H9:=some (some (some (some ((M.φ ^ 2) qk))))
     have vJ:(qi.φ ^ 2) (some none)=H9:=by
      have h:=nG 1 (by rw[a3];omega)
      rw[w3 2 (by omega)] at h
      exact h
     have Pe:(qi.φ ^ 3) (some none)=some (some (some (some ((M.φ ^ 3) qk)))):=by
      have h:=nG 2 (by rw[a3];omega)
      rw[w3 3 (by omega)] at h
      exact h
     have Nv:qi.face (some none)=qi.face H9:=by
      rw[← vJ];exact (q6 qi.φ 2 (some none)).symm
     have gR:qi.src (some none)=D3 (qh.src none):=Kr.symm
     have dS:qi.src H9=D3 (C9 (v 2)):=by
      rw[← rM,← S6]
     have Fn : ¬ qi.graph.Adj (qi.src (some none)) (qi.src H9):=by
      rw[gR,dS,p6]
      rintro (hadj | ⟨_,h2⟩ | ⟨h1,_⟩)
      · exact ja.symm ((x5 (v 2)).mp hadj)
      · rw[← S6] at h2;exact kv (C9.injective h2).symm
      · rw[← S6] at h1;exact (Y5 _ h1.symm).elim
     let B1:=qi.qg (some none) H9
     obtain⟨U8,Y3,N6,Dk,Ha,_,nE,_,_,Sj,Ml,Gu⟩ :=
      qi.z0 (some none) H9 E6 H7 Nv (by simp[H9])
       (by rw[gR,dS];intro h;exact (Y5 _ (D3.injective h).symm).elim)
       Fn (k₁ := 2) (by omega) (by rw[dE];omega) vJ
     have rF:B1.qr (B1.face (some none))=L:=by
      rw[Sj,dE];omega
     have Vn:A4 B1+zj (L+1) =
       A4 qi+zj 3+zj L:=by
      have h:=Gu zj
      rw[dE,show L+1 - 2+1=L by omega] at h
      exact h
     let d8:=some (some (some (some (some (some ((M.φ ^ 3) qk))))))
     have qA:(B1.φ ^ 2) (some none)=d8:=by
      have h:=Ml 1 (by rw[dE];omega)
      rw[Pe] at h
      exact h
     have Ea:B1.face (some none)=B1.face d8:=by
      rw[← qA];exact (q6 B1.φ 2 (some none)).symm
     have sV:B1.src (some none)=N6 (D3 (qh.src none)):=by
      rw[← Ha,gR]
     have wS:B1.src d8=N6 (D3 (C9 (v 3))):=by
      rw[← Dk,← rM,← S6]
     have Ar : ¬ B1.graph.Adj (B1.src (some none)) (B1.src d8):=by
      rw[sV,wS,nE]
      rintro (hadj | ⟨_,h2⟩ | ⟨h1,_⟩)
      ·
       rw[p6] at hadj
       rcases hadj with hadj1 | ⟨_,h2⟩ | ⟨h1,_⟩
       · exact ji.symm ((x5 (v 3)).mp hadj1)
       · rw[← S6] at h2;exact mw (C9.injective h2).symm
       · rw[← S6] at h1;exact (Y5 _ h1.symm).elim
      · rw[dS] at h2;exact mv (C9.injective (D3.injective h2)).symm
      · rw[dS] at h1;exact (Y5 _ (D3.injective h1).symm).elim
     let a6:=B1.qg (some none) d8
     obtain⟨kW,lQ,Cz,_,_,_,Cu,_,_,_,_,Bn⟩ :=
      B1.z0 (some none) d8 U8 Y3 Ea (by simp[d8])
       (by rw[sV,wS];intro h;exact (Y5 _ (D3.injective (N6.injective h)).symm).elim)
       Ar (k₁ := 2) (by omega) (by rw[rF];omega) qA
     have Wp:A4 a6+zj L =
       A4 B1+zj 3+zj (L - 1):=by
      have h:=Bn zj
      rw[rF] at h
      simpa[A4,show L - 2+1=L - 1 by omega] using h
     have uE:zj 3+zj 3+zj 3+zj (L - 1) < zj L:=by
      rcases wg with hL | hL <;> simp[hL,zj]
     have fN:3 ≤ a6.V:=by
      rw[B1.X5,qi.X5,qh.X5,M.aM];omega
     exact⟨_,inferInstance,a6,kW,lQ,fN,by omega,
      ((C9.trans D3.toEmbedding).trans N6.toEmbedding).trans Cz.toEmbedding,
      fun a b Wu =>
       (Cu _ _).mpr (Or.inl ((nE _ _).mpr (Or.inl
        ((p6 _ _).mpr (Or.inl (v5 a b Wu))))))⟩
end
end Triangulate
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
section Homology
variable {D:Type} [Fintype D] (M:DartMap D)
omit [Fintype D] in
lemma k1 (d:D):M.face (M.α d)=M.face (M.σ d):=by
 have h:M.φ (M.α d)=M.σ d:=by simp[DartMap.φ,M.α_sq]
 rw[← h,M.face_φ]
omit [Fintype D] in
lemma q4 (k : ℕ) (d:D):M.src ((M.σ ^ k) d)=M.src d :=
 q6 M.σ k d
omit [Fintype D] in
lemma vA (k : ℕ) (d:D):M.face ((M.φ ^ k) d)=M.face d :=
 q6 M.φ k d
def C1:Submodule ℝ (D → ℝ) where
 carrier:={c:D → ℝ | ∀ d,c (M.α d) = - c d}
 add_mem' ha hb d:=by simp[ha d,hb d];ring
 zero_mem' d:=by simp
 smul_mem' r _ ha d:=by simp[ha d]
def C5:(M.Face → ℝ) →ₗ[ℝ] C1 M where
 toFun g:=⟨fun d=>g (M.face d) - g (M.face (M.α d)),fun d=>by
  simp only[M.α_sq];ring⟩
 map_add' e2 f8:=Subtype.ext (funext fun d=>by
  change (e2 (M.face d)+f8 (M.face d)) - (e2 (M.face (M.α d))+f8 (M.face (M.α d))) =
   (e2 (M.face d) - e2 (M.face (M.α d)))+(f8 (M.face d) - f8 (M.face (M.α d)))
  ring)
 map_smul' r g:=Subtype.ext (funext fun d=>by
  change r * g (M.face d) - r * g (M.face (M.α d)) =
   r * (g (M.face d) - g (M.face (M.α d)))
  ring)
def bdry:C1 M →ₗ[ℝ] (M.Vert → ℝ) where
 toFun c v := ∑ d ∈ Finset.univ.filter (fun d=>M.src d=v),c.1 d
 map_add' Q4 H9:=by ext v;exact Finset.sum_add_distrib
 map_smul' r c:=by ext v;exact (Finset.mul_sum _ _ _).symm
lemma Ck (g:M.Face → ℝ):bdry M (C5 M g)=0:=by
 ext v
 change ∑ d ∈ Finset.univ.filter (fun d=>M.src d=v),
   (g (M.face d) - g (M.face (M.α d)))=0
 have jn : ∀ d:D,g (M.face d) - g (M.face (M.α d)) =
   g (M.face d) - g (M.face (M.σ d)):=fun d=>by rw[M.k1 d]
 simp_rw [jn,Finset.sum_sub_distrib]
 have Yn : ∑ d ∈ Finset.univ.filter (fun d=>M.src d=v),g (M.face (M.σ d)) =
   ∑ d ∈ Finset.univ.filter (fun d=>M.src d=v),g (M.face d):=by
  refine Finset.sum_bij (fun d _ => M.σ d) ?_ ?_ ?_ ?_
  ·
   intro d hd
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hd ⊢
   rw[M.src_σ];exact hd
  · intro a _ b _ h;exact M.σ.injective h
  ·
   intro d hd
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hd
   refine⟨M.σ⁻¹ d,?_,by simp⟩
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   rw[← M.src_σ (M.σ⁻¹ d)];simpa using hd
  · intro _ _;rfl
 rw[Yn,sub_self]
lemma Gi (B2:M.z4) :
  Module.finrank ℝ (LinearMap.ker (C5 M)) ≤ 1:=by
 obtain⟨qk⟩:=B2.1
 have vD : ∀ g:M.Face → ℝ,C5 M g=0 → ∀ f:M.Face,g f=g (M.face qk):=by
  intro g hg
  have hα : ∀ x:D,g (M.face (M.α x))=g (M.face x):=fun x=>by
   have hx:g (M.face x) - g (M.face (M.α x))=0 :=
    congrArg (fun c:C1 M=>c.1 x) hg
   linarith
  have hσ : ∀ x:D,g (M.face (M.σ x))=g (M.face x):=fun x=>by
   rw[← M.k1 x,hα x]
  have Jh : ∀ (n : ℕ) (x:D),g (M.face ((M.σ ^ n) x))=g (M.face x):=by
   intro n;induction n with
   | zero=>intro x;rfl
   | succ n ih=>intro x;rw[pow_succ',m9,hσ,ih]
  have Xp : ∀ x y:D,M.src x=M.src y → g (M.face x)=g (M.face y):=by
   intro x y Wv
   obtain⟨k,hk⟩:=(qb M.σ x y).mp ((qa M.σ x y).mp Wv)
   rw[← hk,Jh]
  have gJ : ∀ {u v:M.Vert},M.graph.Walk u v →
    ∀ x y:D,M.src x=u → M.src y=v → g (M.face x)=g (M.face y):=by
   intro u v w
   induction w with
   | nil=>intro x y hx hy;exact Xp x y (hx.trans hy.symm)
   | @cons a b c hadj _ ih =>
    intro x y hx hy
    obtain⟨_,e,hes,het⟩:=hadj
    have h1:g (M.face x)=g (M.face e):=Xp x e (hx.trans hes.symm)
    have h2:g (M.face e)=g (M.face (M.α e)):=(hα e).symm
    have h3:g (M.face (M.α e))=g (M.face y):=ih (M.α e) y het hy
    exact h1.trans (h2.trans h3)
  intro f
  induction f using Quotient.ind with
  | _ x =>
   obtain⟨w⟩:=B2.2 (M.src x) (M.src qk)
   exact gJ w x qk rfl rfl
 let Nx:LinearMap.ker (C5 M) →ₗ[ℝ] ℝ :=
  {
   toFun:=fun g=>g.1 (M.face qk)
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
 have Ya:Function.Injective Nx:=by
  intro e2 f8 h
  apply Subtype.ext;ext f
  rw[vD e2.1 (LinearMap.mem_ker.mp e2.2) f,
   vD f8.1 (LinearMap.mem_ker.mp f8.2) f]
  exact h
 calc
  Module.finrank ℝ (LinearMap.ker (C5 M))
   ≤ Module.finrank ℝ ℝ := LinearMap.finrank_le_finrank_of_injective Ya
  _ = 1:=Module.finrank_self ℝ
lemma yD:Module.finrank ℝ (C1 M) ≤ M.E:=by
 let Bj:C1 M →ₗ[ℝ] (zr M.α → ℝ) :=
  {
   toFun:=fun c e=>c.1 e.out
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
 have rV : ∀ x y:D,M.α.SameCycle x y → y=x ∨ y=M.α x:=by
  intro x y Wv
  obtain⟨k,hk⟩:=(qb M.α x y).mp Wv
  subst hk
  clear Wv
  induction k with
  | zero=>exact Or.inl rfl
  | succ k ih =>
   rw[pow_succ',m9]
   rcases ih with h | h
   · exact Or.inr (congrArg M.α h)
   · exact Or.inl (by rw[h,M.α_sq])
 have Ya:Function.Injective Bj:=by
  intro Q4 H9 h
  ext d
  have yd:Q4.1 (zb M.α d).out=H9.1 (zb M.α d).out :=
   congrFun h (zb M.α d)
  have Yo:M.α.SameCycle d (zb M.α d).out :=
   (qa M.α d _).mp (Quotient.out_eq (zb M.α d)).symm
  rcases rV d _ Yo with h1 | h1
  · rw[h1] at yd;exact yd
  · rw[h1,Q4.2 d,H9.2 d] at yd;linarith
 have Hj:Fintype.card (zr M.α)=M.E:=by
  have va:Fintype.card D = ∑ e:zr M.α,
    (Finset.univ.filter fun d:D=>zb M.α d=e).card:=by
   simpa using (Finset.card_eq_sum_card_fiberwise (f:=zb M.α)
    (s:=Finset.univ) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _))
  have Bq : ∀ e:zr M.α,
    (Finset.univ.filter fun d:D=>zb M.α d=e).card=2:=by
   intro e
   have Zw:(Finset.univ.filter fun d:D=>zb M.α d=e)={e.out,M.α e.out}:=by
    ext d
    simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
     Finset.mem_singleton]
    constructor
    ·
     intro hd
     have Yo:M.α.SameCycle e.out d :=
      (qa M.α _ d).mp ((Quotient.out_eq e).trans hd.symm)
     exact rV e.out d Yo
    ·
     rintro (rfl | rfl)
     · exact Quotient.out_eq e
     · rw[cY];exact Quotient.out_eq e
   rw[Zw,m8 (by simp[(M.α_ne e.out).symm]),Finset.card_singleton]
  simp_rw [Bq,Finset.sum_const,Finset.card_univ,smul_eq_mul] at va
  have nj:=M.H6
  omega
 calc
  Module.finrank ℝ (C1 M)
   ≤ Module.finrank ℝ (zr M.α → ℝ):=LinearMap.finrank_le_finrank_of_injective Ya
  _ = Fintype.card (zr M.α):=by simp
  _ = M.E:=Hj
def H5 (d:D):C1 M :=
 ⟨fun x=>(if x=d then 1 else 0) - (if x=M.α d then 1 else 0),fun x=>by
  have h1:M.α x=d ↔ x=M.α d :=
   ⟨fun h=>by rw[← h,M.α_sq],fun h=>by rw[h,M.α_sq]⟩
  have h2:M.α x=M.α d ↔ x=d:=M.α.injective.eq_iff
  simp only[h1,h2];ring⟩
lemma d6 (d:D) (v:M.Vert) :
  bdry M (H5 M d) v=(if M.src d=v then 1 else 0) - (if M.dst d=v then 1 else 0):=by
 change ∑ x ∈ Finset.univ.filter (fun x=>M.src x=v),
   ((if x=d then (1 : ℝ) else 0) - (if x=M.α d then 1 else 0)) = _
 rw[Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
 simp only[Finset.mem_filter,Finset.mem_univ,true_and,DartMap.dst]
 rfl
lemma Gh (B2:M.z4) :
  M.V - 1 ≤ Module.finrank ℝ (LinearMap.range (bdry M)):=by
 obtain⟨qk⟩:=B2.1
 let A9:=M.src qk
 let y4:(M.Vert → ℝ) →ₗ[ℝ] ℝ :=
  {
   toFun:=fun f => ∑ v:M.Vert,f v
   map_add' := fun _ _ => Finset.sum_add_distrib
   map_smul' := fun r f=>by simpa using (Finset.mul_sum Finset.univ f r).symm }
 have xT : ∀ {u v:M.Vert},M.graph.Walk u v → ∃ c:C1 M,
   bdry M c=fun x=>(if u=x then (1 : ℝ) else 0) - (if v=x then 1 else 0):=by
  intro u v w
  induction w with
  | nil=>exact⟨0,by ext x;simp⟩
  | @cons a b c hadj _ ih =>
   obtain⟨_,e,hes,het⟩:=hadj
   obtain⟨Q4,m5⟩:=ih
   refine⟨H5 M e+Q4,?_⟩
   ext x
   rw[map_add,Pi.add_apply,d6,m5,hes,het]
   ring
 have Yi:LinearMap.ker y4 ≤ LinearMap.range (bdry M):=by
  intro f hf
  have Bh : ∑ v:M.Vert,f v=0:=LinearMap.mem_ker.mp hf
  have hS : ∀ v:M.Vert,∃ c:C1 M,
    bdry M c=fun x=>(if A9=x then (1 : ℝ) else 0) - (if v=x then 1 else 0) :=
   fun v=>let ⟨w⟩:=B2.2 A9 v;xT w
  choose cs ku using hS
  refine⟨∑ v:M.Vert,(- f v) • cs v,?_⟩
  rw[map_sum]
  ext x
  simp only[Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,ku]
  calc
   ∑ v:M.Vert,(-f v) * ((if A9=x then (1 : ℝ) else 0) - (if v=x then 1 else 0))
    = (∑ v:M.Vert,(-f v) * (if A9=x then (1 : ℝ) else 0)) -
     (∑ v:M.Vert,(-f v) * (if v=x then (1 : ℝ) else 0)):=by
      rw[← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun v _ => by ring
   _ = (-(∑ v:M.Vert,f v)) * (if A9=x then (1 : ℝ) else 0) - (-f x):=by
      congr 1
      · rw[← Finset.sum_mul,Finset.sum_neg_distrib]
      · simp
   _ = f x:=by rw[Bh];ring
 have d4:Function.Surjective y4:=fun r=>by
  refine⟨fun x=>if x=A9 then r else 0,?_⟩
  change ∑ x:M.Vert,(if x=A9 then r else 0)=r
  simp
 have Jc:LinearMap.range y4 = ⊤ := LinearMap.range_eq_top.mpr d4
 have Xo:=LinearMap.finrank_range_add_finrank_ker y4
 rw[Jc,finrank_top] at Xo
 have Vq:Module.finrank ℝ (M.Vert → ℝ)=M.V:=by
  rw[DartMap.V,qd];simp
 have Wm:Module.finrank ℝ ℝ = 1:=Module.finrank_self ℝ
 have Wk:Module.finrank ℝ (LinearMap.ker y4) ≤
   Module.finrank ℝ (LinearMap.range (bdry M)):=Submodule.finrank_mono Yi
 omega
theorem eM (Xb:M.qj)
  (c:D → ℝ) (lM : ∀ d,c (M.α d) = - c d)
  (d7 : ∀ v:M.Vert,∑ d ∈ Finset.univ.filter (fun d=>M.src d=v),c d=0) :
  ∃ g:M.Face → ℝ,∀ d:D,g (M.face d) - g (M.face (M.α d))=c d:=by
 have Yi:LinearMap.range (C5 M) ≤ LinearMap.ker (bdry M):=by
  rintro _ ⟨g,rfl⟩
  exact LinearMap.mem_ker.mpr (Ck M g)
 have Uh:=LinearMap.finrank_range_add_finrank_ker (C5 M)
 have Wo:=LinearMap.finrank_range_add_finrank_ker (bdry M)
 have Vr:Module.finrank ℝ (M.Face → ℝ)=M.F:=by
  rw[DartMap.F,qd];simp
 have Uo:=Gi M Xb.1
 have nw:=yD M
 have Wh:=Gh M Xb.1
 have Us:1 ≤ M.V:=by
  obtain⟨qk⟩:=Xb.1.1
  rw[DartMap.V,qd]
  exact Fintype.card_pos_iff.mpr ⟨M.src qk⟩
 have Vk:=Xb.2
 have Jp:Module.finrank ℝ (LinearMap.ker (bdry M)) ≤
   Module.finrank ℝ (LinearMap.range (C5 M)):=by omega
 have Wq:LinearMap.range (C5 M)=LinearMap.ker (bdry M) :=
  Submodule.eq_of_le_of_finrank_le Yi Jp
 have Xk:(⟨c,lM⟩:C1 M) ∈ LinearMap.range (C5 M):=by
  rw[Wq]
  exact LinearMap.mem_ker.mpr (funext d7)
 obtain⟨g,hg⟩:=Xk
 exact⟨g,fun d=>congrArg (fun x:C1 M=>x.1 d) hg⟩
end Homology
section TriangulationStar
variable {D:Type} [Fintype D] (T:DartMap D)
def qs (v:T.Vert) : ℕ :=
 (Finset.univ.filter fun d:D=>T.src d=v).card
def G2 (v:T.Vert) (f:T.Face):Prop :=
 ∃ d:D,T.src d=v ∧ T.face d=f
lemma z8 (v:T.Vert):0 < T.qs v:=by
 induction v using Quotient.ind with
 | _ d =>
  change 0 < T.qs (T.src d)
  exact Finset.card_pos.mpr ⟨d,by simp⟩
lemma qt (d:D) :
  (T.σ ^ T.qs (T.src d)) d=d ∧
  ∀ k : ℕ,0 < k → k < T.qs (T.src d) → (T.σ ^ k) d≠d:=by
 obtain⟨k,Xg,hkeq,hkmin⟩:=zk T.σ (Equiv.Perm.SameCycle.refl T.σ d)
 have Xc : ∀ q : ℕ,(T.σ ^ (k * q)) d=d:=by
  intro q;induction q with
  | zero=>simp
  | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hkeq,ih]
 have Yn:(Finset.univ.filter fun x:D=>T.src x=T.src d) =
   (Finset.range k).image (fun i=>(T.σ ^ i) d):=by
  ext x
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_range]
  constructor
  ·
   intro hx
   have D1:T.σ.SameCycle d x:=((qa T.σ x d).mp hx).symm
   obtain⟨m,_,hm⟩:=q2 T.σ D1
   refine⟨m % k,Nat.mod_lt m Xg,?_⟩
   rw[← hm]
   conv_rhs=>rw[← Nat.div_add_mod m k,add_comm,pow_add,m9,Xc]
  ·
   rintro⟨i,_,rfl⟩
   exact q6 T.σ i d
 have Ya:Set.InjOn (fun i=>(T.σ ^ i) d) (Finset.range k:Set ℕ):=by
  intro i hi j hj hij
  simp only[Finset.coe_range,Set.mem_Iio] at hi hj
  by_contra Ws
  rcases lt_or_gt_of_ne Ws with Xh | Xh
  ·
   have K9:(T.σ ^ (j - i)) d=d:=by
    apply (T.σ ^ i).injective
    rw[← m9,← pow_add,show i+(j - i)=j by omega]
    exact hij.symm
   exact (hkmin (j - i) (by omega) (by omega)).1 K9
  ·
   have K9:(T.σ ^ (i - j)) d=d:=by
    apply (T.σ ^ j).injective
    rw[← m9,← pow_add,show j+(i - j)=i by omega]
    exact hij
   exact (hkmin (i - j) (by omega) (by omega)).1 K9
 have E5:T.qs (T.src d)=k:=by
  dsimp only[qs]
  rw[Yn,Finset.card_image_of_injOn Ya,Finset.card_range]
 rw[E5]
 exact⟨hkeq,fun j vd hjk=>(hkmin j vd hjk).1⟩
lemma ql (d:D) {i j : ℕ}
  (hi:i < T.qs (T.src d)) (hj:j < T.qs (T.src d)) :
  (T.σ ^ i) d=(T.σ ^ j) d ↔ i=j:=by
 constructor
 ·
  intro Wq
  by_contra Ws
  rcases lt_or_gt_of_ne Ws with Xh | Xh
  ·
   have K9:(T.σ ^ (j - i)) d=d:=by
    apply (T.σ ^ i).injective
    rw[← m9,← pow_add,show i+(j - i)=j by omega]
    exact Wq.symm
   exact (T.qt d).2 (j - i) (by omega) (by omega) K9
  ·
   have K9:(T.σ ^ (i - j)) d=d:=by
    apply (T.σ ^ j).injective
    rw[← m9,← pow_add,show j+(i - j)=i by omega]
    exact Wq
   exact (T.qt d).2 (i - j) (by omega) (by omega) K9
 · rintro rfl;rfl
omit [Fintype D] in
lemma wA (hT:T.q8) (d:D):T.φ (T.φ (T.φ d))=d:=by
 have h:=hT.2.2 d
 simpa[pow_succ',m9] using h
omit [Fintype D] in
lemma l2 (hT:T.q8) (d:D):(T.φ ^ 2) (T.σ d)=T.α d:=by
 have h1:T.φ (T.α d)=T.σ d:=by simp[DartMap.φ,T.α_sq]
 rw[← h1,← m9,← pow_succ]
 exact hT.2.2 (T.α d)
lemma Vg (hT:T.q8) (Ym:3 ≤ T.V) (f:T.Face) :
  T.qr f=3:=by
 have vt:=T.v9 hT.1.1 hT.2.1 Ym f
 induction f using Quotient.ind with
 | _ d =>
  change T.qr (T.face d)=3
  change 3 ≤ T.qr (T.face d) at vt
  by_contra Ws
  have Zb:3 < T.qr (T.face d):=by omega
  exact (T.q5 d).2 3 (by omega) Zb (hT.2.2 d)
lemma W0 (hT:T.q8) (d x:D) (hx:T.face x=T.face d) :
  x=d ∨ x=T.φ d ∨ x=(T.φ ^ 2) d:=by
 have D1:T.φ.SameCycle d x:=((qa T.φ x d).mp hx).symm
 obtain⟨m,_,hm⟩:=q2 T.φ D1
 have Xc : ∀ q : ℕ,(T.φ ^ (3 * q)) d=d:=by
  intro q;induction q with
  | zero=>simp
  | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hT.2.2 d,ih]
 have Wy:(T.φ ^ (m % 3)) d=x:=by
  rw[← hm]
  conv_rhs=>rw[← Nat.div_add_mod m 3,add_comm,pow_add,m9,Xc]
 have Xh:m % 3 < 3:=Nat.mod_lt m (by omega)
 interval_cases h:m % 3
 · left;simpa[h] using Wy.symm
 · right;left;simpa[h] using Wy.symm
 · right;right;simpa[h] using Wy.symm
omit [Fintype D] in
lemma jT (hT:T.q8) (d:D) :
  T.src d≠T.dst d ∧ T.dst d≠T.dst (T.φ d) ∧ T.dst (T.φ d)≠T.src d:=by
 have h1:T.src d≠T.dst d:=hT.2.1.1 d
 have h2:T.src (T.φ d)≠T.dst (T.φ d):=hT.2.1.1 (T.φ d)
 rw[T.src_φ] at h2
 have h3:T.src ((T.φ ^ 2) d)≠T.dst ((T.φ ^ 2) d):=hT.2.1.1 ((T.φ ^ 2) d)
 have Zz:T.src ((T.φ ^ 2) d)=T.dst (T.φ d):=by
  rw[← T.src_φ (T.φ d)];rfl
 have ym:T.dst ((T.φ ^ 2) d)=T.src d:=by
  rw[← T.src_φ ((T.φ ^ 2) d)]
  have:T.φ ((T.φ ^ 2) d)=d:=by rw[← m9,← pow_succ'];exact hT.2.2 d
  rw[this]
 rw[Zz,ym] at h3
 exact⟨h1,h2,h3⟩
lemma Jn (hT:T.q8) (d:D):T.face d≠T.face (T.α d):=by
 intro Wq
 rcases W0 T hT d (T.α d) Wq.symm with h | h | h
 · exact T.α_ne d h
 ·
  have Xp:=congrArg T.src h
  rw[T.src_φ] at Xp
  have Yu:=congrArg T.dst h
  have h1:T.dst (T.α d)=T.src d:=by simp[DartMap.dst,T.α_sq]
  rw[h1] at Yu
  exact (jT T hT d).2.2 Yu.symm
 ·
  have Xp:=congrArg T.src h
  have Zz:T.src ((T.φ ^ 2) d)=T.dst (T.φ d):=by rw[← T.src_φ (T.φ d)];rfl
  rw[Zz] at Xp
  exact (jT T hT d).2.1 Xp
lemma aG (hT:T.q8) (v:T.Vert):2 ≤ T.qs v:=by
 induction v using Quotient.ind with
 | _ d =>
  change 2 ≤ T.qs (T.src d)
  have Xr:=T.z8 (T.src d)
  by_contra Xh
  have h1:T.qs (T.src d)=1:=by omega
  have hσd:T.σ d=d:=by simpa[h1] using (T.qt d).1
  have hα : (T.φ ^ 2) d=T.α d:=by simpa[hσd] using l2 T hT d
  have Q7:T.src (T.φ d)=T.dst (T.φ d):=by
   rw[T.src_φ,← T.src_φ (T.φ d)]
   change T.dst d=T.src ((T.φ ^ 2) d)
   rw[hα];rfl
  exact hT.2.1.1 (T.φ d) Q7
lemma eN (hT:T.q8) (Zp:4 ≤ T.V) (v:T.Vert) :
  3 ≤ T.qs v:=by
 induction v using Quotient.ind with
 | _ qk =>
  change 3 ≤ T.qs (T.src qk)
  have pf:=aG T hT (T.src qk)
  by_contra Xh
  have h2:T.qs (T.src qk)=2:=by omega
  let qe:=T.σ qk
  have Uk:qe≠qk:=(T.qt qk).2 1 (by omega) (by omega)
  have uM:T.σ qe=qk:=by
   have h:=(T.qt qk).1
   rw[h2] at h;simpa[qe,pow_succ',m9] using h
  let K6:=T.φ qk
  let C7:=T.φ qe
  have kZ:(T.φ ^ 2) qk=T.α qe:=by
   simpa[uM] using l2 T hT qe
  have gG:(T.φ ^ 2) qe=T.α qk:=by
   simpa[qe] using l2 T hT qk
  have nR:K6=T.α C7:=by
   apply hT.2.1.2
   ·
    rw[T.src_φ]
    change T.dst qk=T.dst C7
    rw[← T.src_φ C7]
    change T.dst qk=T.src ((T.φ ^ 2) qe)
    rw[gG];rfl
   ·
    change T.dst K6=T.src (T.α (T.α C7))
    rw[T.α_sq,T.src_φ,← T.src_φ K6]
    change T.src ((T.φ ^ 2) qk)=T.dst qe
    rw[kZ];rfl
  have Fj:T.σ (T.α qk)=K6:=by simp[K6,DartMap.φ]
  have Ts:T.σ K6=T.α qk:=by
   rw[nR];change T.φ C7=T.α qk
   exact gG
  have Ke:T.σ (T.α qe)=C7:=by simp[C7,DartMap.φ]
  have Mx:T.σ C7=T.α qe:=by
   have My:C7=T.α K6:=by rw[nR,T.α_sq]
   rw[My];change T.φ K6=T.α qe
   exact kZ
  have lH : ∀ {a b:D},T.σ a=b → T.σ b=a → ∀ x:D,T.src x=T.src a → x=a ∨ x=b:=by
   intro a b Wu hba x hx
   obtain⟨m,_,hm⟩:=q2 T.σ ((qa T.σ x a).mp hx).symm
   have Xz : ∀ n : ℕ,(T.σ ^ n) a=a ∨ (T.σ ^ n) a=b:=by
    intro n;induction n with
    | zero=>exact Or.inl rfl
    | succ n ih =>
     rw[pow_succ',m9]
     rcases ih with h | h
     · exact Or.inr (by rw[h,Wu])
     · exact Or.inl (by rw[h,hba])
   rw[← hm];exact Xz m
  have k3 : ∀ {a b:T.Vert},T.graph.Walk a b →
    (a=T.src qk ∨ a=T.dst qk ∨ a=T.dst qe) →
    (b=T.src qk ∨ b=T.dst qk ∨ b=T.dst qe):=by
   intro a b w
   induction w with
   | nil=>exact id
   | @cons u z _ hadj _ ih =>
    intro hu;apply ih
    obtain⟨_,x,Yb,hxz⟩:=hadj
    rcases hu with rfl | rfl | rfl
    ·
     rcases lH (rfl:T.σ qk=qe) uM x Yb with rfl | rfl
     · exact Or.inr (Or.inl hxz.symm)
     · exact Or.inr (Or.inr hxz.symm)
    ·
     rcases lH Fj Ts x Yb with rfl | rfl
     · exact Or.inl (by simpa[DartMap.dst,T.α_sq] using hxz.symm)
     ·
      right;right
      rw[← hxz,← T.src_φ K6]
      change T.src ((T.φ ^ 2) qk)=T.dst qe
      rw[kZ];rfl
    ·
     rcases lH Ke Mx x Yb with rfl | rfl
     ·
      left
      rw[← hxz];change T.src (T.α (T.α qe))=T.src qk
      rw[T.α_sq];exact T.src_σ qk
     ·
      right;left
      rw[← hxz,← T.src_φ C7]
      change T.src ((T.φ ^ 2) qe)=T.dst qk
      rw[gG];rfl
  have Wx : ∀ u:T.Vert,u=T.src qk ∨ u=T.dst qk ∨ u=T.dst qe:=fun u =>
   let ⟨w⟩:=hT.1.1.2 (T.src qk) u;k3 w (Or.inl rfl)
  have Ym:T.V ≤ 3:=by
   rw[DartMap.V,qd]
   have Wr:(Finset.univ:Finset T.Vert) ⊆ {T.src qk,T.dst qk,T.dst qe}:=by
    intro u _;simp[Wx u]
   have Yi:=Finset.card_le_card Wr
   have xk:({T.src qk,T.dst qk,T.dst qe}:Finset T.Vert).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by
     have:({T.dst qk,T.dst qe}:Finset T.Vert).card ≤ 2:=Finset.card_le_two
     omega)
   simpa[Vert] using Yi.trans xk
  omega
lemma z6 (hT:T.q8) (qk:D) {r s : ℕ}
  (hr:r < T.qs (T.src qk)) (hs:s < T.qs (T.src qk))
  (Wq:T.dst ((T.σ ^ r) qk)=T.dst ((T.σ ^ s) qk)):r=s:=by
 have hd:(T.σ ^ r) qk=(T.σ ^ s) qk :=
  hT.2.1.2 _ _ ((q6 T.σ r qk).trans (q6 T.σ s qk).symm) Wq
 exact (T.ql qk hr hs).mp hd
lemma zq (hT:T.q8) (qk:D) {r s : ℕ}
  (hr:r < T.qs (T.src qk)) (hs:s < T.qs (T.src qk))
  (Wq:T.face ((T.σ ^ r) qk)=T.face ((T.σ ^ s) qk)):r=s:=by
 rcases W0 T hT ((T.σ ^ s) qk) ((T.σ ^ r) qk) Wq with h | h | h
 · exact (T.ql qk hr hs).mp h
 ·
  exfalso
  have Xp:T.src ((T.σ ^ r) qk)=T.dst ((T.σ ^ s) qk):=by rw[h,T.src_φ]
  rw[T.q4 r qk,← T.q4 s qk] at Xp
  exact hT.2.1.1 ((T.σ ^ s) qk) Xp
 ·
  exfalso
  have Xp:T.src ((T.σ ^ r) qk)=T.dst (T.φ ((T.σ ^ s) qk)):=by
   rw[h,← T.src_φ (T.φ ((T.σ ^ s) qk))];rfl
  rw[T.q4 r qk,← T.q4 s qk] at Xp
  exact (jT T hT ((T.σ ^ s) qk)).2.2 Xp.symm
lemma mN (hT:T.q8) (qk:D) (u:T.Vert) :
  T.graph.Adj (T.src qk) u ↔ ∃ r < T.qs (T.src qk),u=T.dst ((T.σ ^ r) qk):=by
 constructor
 ·
  rintro⟨_,d,hds,hdt⟩
  have D1:T.σ.SameCycle qk d:=((qa T.σ d qk).mp hds).symm
  obtain⟨m,_,hm⟩:=q2 T.σ D1
  let k:=T.qs (T.src qk)
  have Xl:=(T.qt qk).1
  have Xc : ∀ q : ℕ,(T.σ ^ (k * q)) qk=qk:=by
   intro q;induction q with
   | zero=>simp
   | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Xl,ih]
  have Wy:(T.σ ^ (m % k)) qk=d:=by
   rw[← hm]
   conv_rhs=>rw[← Nat.div_add_mod m k,add_comm,pow_add,m9,Xc]
  exact⟨m % k,Nat.mod_lt m (T.z8 (T.src qk)),by rw[← hdt,Wy]⟩
 ·
  rintro⟨r,_,rfl⟩
  refine⟨?_,(T.σ ^ r) qk,T.q4 r qk,rfl⟩
  rw[← T.q4 r qk]
  exact hT.2.1.1 ((T.σ ^ r) qk)
lemma zm (hT:T.q8) (qk:D) (r : ℕ) (v:T.Vert) :
  T.G2 v (T.face ((T.σ ^ (r+1)) qk)) ↔
   v=T.src qk ∨ v=T.dst ((T.σ ^ r) qk) ∨ v=T.dst ((T.σ ^ (r+1)) qk):=by
 let dr:=(T.σ ^ r) qk
 let yw:=(T.σ ^ (r+1)) qk
 have mf:yw=T.σ dr:=by simp[dr,yw,pow_succ',m9]
 have hφ2:(T.φ ^ 2) yw=T.α dr:=by rw[mf];exact l2 T hT dr
 constructor
 ·
  rintro⟨x,rfl,hxf⟩
  rcases W0 T hT yw x hxf with rfl | rfl | rfl
  · exact Or.inl (q6 T.σ (r+1) qk)
  · exact Or.inr (Or.inr (T.src_φ yw))
  · rw[hφ2];exact Or.inr (Or.inl rfl)
 ·
  rintro (rfl | rfl | rfl)
  · exact⟨yw,q6 T.σ (r+1) qk,rfl⟩
  · exact⟨(T.φ ^ 2) yw,by rw[hφ2];rfl,q6 T.φ 2 yw⟩
  · exact⟨T.φ yw,T.src_φ yw,T.face_φ yw⟩
lemma wY (qk:D) (f:T.Face) :
  T.G2 (T.src qk) f ↔ ∃ r < T.qs (T.src qk),f=T.face ((T.σ ^ r) qk):=by
 constructor
 ·
  rintro⟨d,hds,rfl⟩
  have D1:T.σ.SameCycle qk d:=((qa T.σ d qk).mp hds).symm
  obtain⟨m,_,hm⟩:=q2 T.σ D1
  let k:=T.qs (T.src qk)
  have Xl:=(T.qt qk).1
  have Xc : ∀ q : ℕ,(T.σ ^ (k * q)) qk=qk:=by
   intro q;induction q with
   | zero=>simp
   | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Xl,ih]
  have Wy:(T.σ ^ (m % k)) qk=d:=by
   rw[← hm]
   conv_rhs=>rw[← Nat.div_add_mod m k,add_comm,pow_add,m9,Xc]
  exact⟨m % k,Nat.mod_lt m (T.z8 (T.src qk)),by rw[Wy]⟩
 ·
  rintro⟨r,_,rfl⟩
  exact⟨(T.σ ^ r) qk,q6 T.σ r qk,rfl⟩
theorem Qb (hT:T.q8) (Zp:4 ≤ T.V) (qk:D) :
  ∃ i : ℕ,1 ≤ i ∧ i < T.qs (T.src qk) - 1 ∧
   ∀ j : ℕ,j ≤ T.qs (T.src qk) - 1 →
    T.graph.Adj (T.dst ((T.σ ^ i) qk)) (T.dst ((T.σ ^ j) qk)) →
    j+1=i ∨ i+1=j:=by
 let A9:=T.src qk
 have Kh:3 ≤ T.qs (T.src qk):=eN T hT Zp (T.src qk)
 let k:=T.qs (T.src qk) - 1
 have zH:k=T.qs (T.src qk) - 1:=rfl
 have ke:2 ≤ k:=by omega
 let d : ℕ → D:=fun r=>(T.σ ^ r) qk
 let w : ℕ → T.Vert:=fun r=>T.dst (d r)
 let h : ℕ → T.Face:=fun r=>T.face (d r)
 let mj : ℕ → ℕ → Prop:=fun a b =>
  a < b ∧ b ≤ k ∧ a+2 ≤ b ∧ ¬ (a=0 ∧ b=k) ∧ T.graph.Adj (w a) (w b)
 by_cases yb : ∃ m : ℕ,∃ a b : ℕ,b - a=m ∧ mj a b
 ·
  let m:=Nat.find yb
  obtain⟨a,b,hba,Wl,nl,ha2b,hnot0k,De⟩:=Nat.find_spec yb
  have Xw : ∀ a' b',mj a' b' → m ≤ b' - a' := fun a' b' hbad =>
   Nat.find_min' yb ⟨a',b',rfl,hbad⟩
  refine⟨a+1,by omega,by omega,?_⟩
  intro j hjk gB
  by_contra Jx
  push Not at Jx
  have Vw:j≠a+1:=fun Wq=>gB.ne (by rw[Wq])
  have Vh:j≠a:=by omega
  have Uy:j≠a+2:=by omega
  by_cases hmid:a+2 < j ∧ j ≤ b
  ·
   have Ka:mj (a+1) j:=⟨by omega,by omega,by omega,by omega,gB⟩
   have:=Xw (a+1) j Ka
   omega
  ·
   have yd:j < a ∨ b < j:=by omega
   obtain⟨_,e_ab,kY,kV⟩:=De
   let c:D → ℝ := fun x =>
    (H5 T (d a)).1 x+(H5 T e_ab).1 x+(H5 T (T.α (d b))).1 x
   have lM : ∀ x,c (T.α x) = - c x:=fun x=>by
    dsimp only[c]
    rw[(H5 T (d a)).2 x,(H5 T e_ab).2 x,(H5 T (T.α (d b))).2 x]
    ring
   have d7 : ∀ v:T.Vert,∑ x ∈ Finset.univ.filter (fun x=>T.src x=v),c x=0:=by
    intro v
    dsimp only[c]
    rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
    change bdry T (H5 T (d a)) v+bdry T (H5 T e_ab) v +
     bdry T (H5 T (T.α (d b))) v=0
    rw[d6,d6,d6]
    have h1:T.src (d a)=A9:=q6 T.σ a qk
    have h2:T.dst (d a)=w a:=rfl
    have h3:T.src (T.α (d b))=w b:=rfl
    have h4:T.dst (T.α (d b))=A9:=by
     change T.src (T.α (T.α (d b)))=A9
     rw[T.α_sq];exact T.q4 b qk
    rw[h1,h2,kY,kV,h3,h4]
    ring
   obtain⟨χ,hχ⟩:=eM T hT.1 c lM d7
   have T3 : ∀ x:D,χ (T.face x) - χ (T.face (T.σ x))=c x:=fun x=>by
    rw[← k1];exact hχ x
   have zy : ∀ r,w r≠A9:=fun r=>by
    intro Wq;apply hT.2.1.1 (d r)
    exact (q6 T.σ r qk).trans Wq.symm
   have Hg : ∀ r,r ≤ k → c (d r)=(if r=a then 1 else 0) - (if r=b then 1 else 0):=by
    intro r Xo
    have dH:T.src (d r)=A9:=q6 T.σ r qk
    have Wt:d r≠T.α (d a):=fun Wq=>zy a (by rw[← dH,Wq];rfl)
    have Ww:d r≠e_ab:=fun Wq=>zy a (by rw[← kY,← Wq,dH])
    have vj:d r≠T.α e_ab:=fun Wq=>zy b (by rw[← kV,DartMap.dst,← Wq,dH])
    have wz:d r≠T.α (d b):=fun Wq=>zy b (by rw[← dH,Wq];rfl)
    have Mo:d r=d a ↔ r=a:=T.ql qk (by omega) (by omega)
    have Kn:d r=d b ↔ r=b:=T.ql qk (by omega) (by omega)
    dsimp only[c,H5]
    rw[T.α_sq]
    simp only[Mo,Kn,Wt,Ww,vj,wz,if_false]
    ring
   have vY : ∀ r,r ≤ k → χ (h r) = χ (h 0) - (if a < r ∧ r ≤ b then 1 else 0):=by
    intro r
    induction r with
    | zero=>intro _;simp
    | succ r ih =>
     intro Xo
     have zs : χ (h r) - χ (h (r+1))=c (d r):=by
      have Hc:d (r+1)=T.σ (d r):=by simp[d,pow_succ',m9]
      simpa[h,Hc] using T3 (d r)
     rw[ih (by omega),Hg r (by omega)] at zs
     by_cases hra:r=a
     ·
      subst hra
      rw[if_neg (by omega),if_pos rfl,if_neg (by omega)] at zs
      rw[if_pos (by omega)]
      linarith
     ·
      by_cases hrb:r=b
      ·
       subst hrb
       rw[if_pos (by omega),if_neg hra,if_pos rfl] at zs
       rw[if_neg (by omega)]
       linarith
      ·
       by_cases sQ:a < r ∧ r ≤ b
       ·
        rw[if_pos sQ,if_neg hra,if_neg hrb] at zs
        rw[if_pos (by omega)]
        linarith
       ·
        rw[if_neg sQ,if_neg hra,if_neg hrb] at zs
        rw[if_neg (by omega)]
        linarith
   have X8 : ∀ u:T.Vert,u≠A9 → u≠w a → u≠w b →
     ∀ x y:D,T.src x=u → T.src y=u → χ (T.face x) = χ (T.face y):=by
    intro u hu0 hua hub
    have vr : ∀ x:D,T.src x=u → c x=0:=by
     intro x Yb
     have h1:x≠d a:=fun Wq=>hu0 (by rw[← Yb,Wq];exact q6 T.σ a qk)
     have h2:x≠T.α (d a):=fun Wq=>hua (by rw[← Yb,Wq];rfl)
     have h3:x≠e_ab:=fun Wq=>hua (by rw[← Yb,Wq,kY])
     have h4:x≠T.α e_ab:=fun Wq=>hub (by rw[← Yb,Wq];exact kV)
     have h5:x≠T.α (d b):=fun Wq=>hub (by rw[← Yb,Wq];rfl)
     have h6:x≠d b:=fun Wq=>hu0 (by rw[← Yb,Wq];exact q6 T.σ b qk)
     dsimp only[c,H5]
     rw[T.α_sq]
     simp[h1,h2,h3,h4,h5,h6]
    have s6 : ∀ x:D,T.src x=u → χ (T.face (T.σ x)) = χ (T.face x):=fun x hx=>by
     have:=T3 x
     rw[vr x hx] at this
     linarith
    have v7 : ∀ (n : ℕ) (x:D),T.src x=u → χ (T.face ((T.σ ^ n) x)) = χ (T.face x):=by
     intro n;induction n with
     | zero=>intro x _;rfl
     | succ n ih =>
      intro x hx
      rw[pow_succ',m9,s6 _ ((q6 T.σ n x).trans hx),ih x hx]
    intro x y hx hy
    obtain⟨n,hn⟩:=(qb T.σ x y).mp
     ((qa T.σ x y).mp (hx.trans hy.symm))
    rw[← hn,v7 n x hx]
   obtain⟨_,e,hes,het⟩:=gB
   have Gx:w (a+1)≠w a:=fun Wq=>by
    have:=z6 T hT qk (r:=a+1) (s:=a) (by omega) (by omega) Wq;omega
   have Pm:w (a+1)≠w b:=fun Wq=>by
    have:=z6 T hT qk (r:=a+1) (s:=b) (by omega) (by omega) Wq;omega
   have Je:w j≠w a:=fun Wq=>by
    have:=z6 T hT qk (r:=j) (s:=a) (by omega) (by omega) Wq;omega
   have Ec:w j≠w b:=fun Wq=>by
    have:=z6 T hT qk (r:=j) (s:=b) (by omega) (by omega) Wq;omega
   have We : χ (T.face e) = χ (h (a+1)):=by
    have:=X8 (w (a+1)) (zy (a+1)) Gx Pm
     e (T.φ (d (a+1))) hes (T.src_φ (d (a+1)))
    simpa[h,T.face_φ] using this
   have Vy : χ (T.face e) = χ (h j):=by
    have:=X8 (w j) (zy j) Je Ec
     (T.φ e) (T.φ (d j)) (by rw[T.src_φ];exact het) (T.src_φ (d j))
    simpa[h,T.face_φ] using this
   have Zr:=vY (a+1) (by omega)
   have Zy:=vY j hjk
   rw[if_pos (by omega:a < a+1 ∧ a+1 ≤ b)] at Zr
   rw[if_neg (by omega : ¬ (a < j ∧ j ≤ b))] at Zy
   linarith
 ·
  push Not at yb
  refine⟨1,by omega,by omega,?_⟩
  intro j hjk hadj1
  by_contra Xx
  push Not at Xx
  have Vj:j≠1:=fun Wq=>hadj1.ne (by rw[Wq])
  have ri:3 ≤ j:=by omega
  exact yb (j - 1) 1 j rfl ⟨by omega,hjk,by omega,by omega,hadj1⟩
end TriangulationStar
section TriangulationContraction
variable {D:Type} [Fintype D] (T:DartMap D)
set_option maxHeartbeats 800000 in
theorem Jt (hT:T.q8) (Zp:4 ≤ T.V) (qk:D) :
  ∃ (i : ℕ) (m : ℕ) (D' : Type) (_ : Fintype D') (T' : DartMap D') (zo:D'),
   1 ≤ i ∧ i < T.qs (T.src qk) - 1 ∧
   T'.q8 ∧
   T'.V+1=T.V ∧
   T'.qs (T'.src zo) - 1=(T.qs (T.src qk) - 1) - 1+m ∧
   ∃ (p:T.Vert → T'.Vert) (qF:T.Face → T'.Face),
    p (T.src qk)=T'.src zo ∧
    p (T.dst ((T.σ ^ i) qk))=T'.src zo ∧
    (∀ a b:T.Vert,p a=p b ↔
     a=b ∨ (a=T.src qk ∧ b=T.dst ((T.σ ^ i) qk)) ∨
     (a=T.dst ((T.σ ^ i) qk) ∧ b=T.src qk)) ∧
    (∀ r,r ≤ i - 1 → T'.dst ((T'.σ ^ r) zo)=p (T.dst ((T.σ ^ r) qk))) ∧
    (∀ r,i+m ≤ r → r ≤ (T.qs (T.src qk) - 1) - 1+m →
     T'.dst ((T'.σ ^ r) zo)=p (T.dst ((T.σ ^ (r+1 - m)) qk))) ∧
    qF (T.face qk)=T'.face zo ∧
    (∀ f:T.Face,f≠T.face qk → qF f≠T'.face zo) ∧
    qF (T.face ((T.σ ^ i) qk))=T'.face ((T'.σ ^ i) zo) ∧
    qF (T.face ((T.σ ^ (i+1)) qk))=T'.face ((T'.σ ^ (i+m)) zo) ∧
    (∀ r,r < i - 1 → qF (T.face ((T.σ ^ (r+1)) qk))=T'.face ((T'.σ ^ (r+1)) zo)) ∧
    (∀ r,i < r → r < T.qs (T.src qk) - 1 →
     qF (T.face ((T.σ ^ (r+1)) qk))=T'.face ((T'.σ ^ (r+m)) zo)) ∧
    (∀ R9 T1:T.Face,R9≠T.face ((T.σ ^ i) qk) → R9≠T.face ((T.σ ^ (i+1)) qk) →
     T1≠T.face ((T.σ ^ i) qk) → T1≠T.face ((T.σ ^ (i+1)) qk) →
     qF R9=qF T1 → R9=T1) ∧
    (∀ f' : T'.Face,f' ≠ T'.face zo →
     ∃ f:T.Face,f≠T.face qk ∧ f≠T.face ((T.σ ^ i) qk) ∧
      f≠T.face ((T.σ ^ (i+1)) qk) ∧ qF f=f') ∧
    (∀ a:T.Vert,∀ f:T.Face,T.G2 a f → T'.G2 (p a) (qF f)) ∧
    (∀ f:T.Face,T.G2 (T.dst ((T.σ ^ i) qk)) f →
     f≠T.face qk ∧
     ∃ r,i - 1 ≤ r ∧ r ≤ i - 1+m ∧ qF f=T'.face ((T'.σ ^ (r+1)) zo)):=by
 obtain⟨i,hi1,hik,hcontr⟩:=T.Qb hT Zp qk
 let A9:=T.src qk
 let xh:=T.qs (T.src qk)
 have Kh:3 ≤ xh:=T.eN hT Zp (T.src qk)
 let k:=xh - 1
 have zH:k=xh - 1:=rfl
 let ds : ℕ → D:=fun r=>(T.σ ^ r) qk
 let w : ℕ → T.Vert:=fun r=>T.dst (ds r)
 let d:=ds i
 let dL:=ds (i - 1)
 let dR:=ds (i+1)
 let u:=w i
 let eL:=T.φ d
 let eR:=T.φ dR
 have kK:T.σ dL=d:=by
  change T.σ ((T.σ ^ (i - 1)) qk)=(T.σ ^ i) qk
  rw[← m9,← pow_succ',show i - 1+1=i by omega]
 have bW:T.σ d=dR:=by
  change T.σ ((T.σ ^ i) qk)=(T.σ ^ (i+1)) qk
  rw[← m9,← pow_succ']
 have L7 : ∀ r,T.src (ds r)=A9:=fun r=>T.q4 r qk
 have zy : ∀ r,w r≠A9:=fun r Wq=>hT.2.1.1 (ds r) ((L7 r).trans Wq.symm)
 have x0:(T.φ ^ 2) d=T.α dL:=by rw[← kK];exact T.l2 hT dL
 have k9:(T.φ ^ 2) dR=T.α d:=by rw[← bW];exact T.l2 hT d
 have Q2:T.src d=A9:=L7 i
 have u7:T.dst d=u:=rfl
 have w1:T.src (T.α d)=u:=rfl
 have eC:T.dst (T.α d)=A9:=by
  change T.src (T.α (T.α d))=A9;rw[T.α_sq];exact Q2
 have R6:T.src eL=u:=T.src_φ d
 have p5:T.dst eL=w (i - 1):=by
  rw[← T.src_φ eL];change T.src ((T.φ ^ 2) d)=w (i - 1);rw[x0];rfl
 have P2:T.src (T.α eL)=w (i - 1):=p5
 have tL:T.dst (T.α eL)=u:=by
  change T.src (T.α (T.α eL))=u;rw[T.α_sq];exact R6
 have Y6:T.src eR=w (i+1):=T.src_φ dR
 have kJ:T.dst eR=u:=by
  rw[← T.src_φ eR];change T.src ((T.φ ^ 2) dR)=u;rw[k9];rfl
 have R0:T.src (T.α eR)=u:=kJ
 have U6:T.dst (T.α eR)=w (i+1):=by
  change T.src (T.α (T.α eR))=w (i+1);rw[T.α_sq];exact Y6
 have Z4:u≠A9:=zy i
 have m2:w (i - 1)≠A9:=zy (i - 1)
 have aK:w (i+1)≠A9:=zy (i+1)
 have Q6:w (i - 1)≠u:=fun h=>by
  have:=T.z6 hT qk (r:=i - 1) (s:=i) (by omega) (by omega) h;omega
 have T9:w (i+1)≠u:=fun h=>by
  have:=T.z6 hT qk (r:=i+1) (s:=i) (by omega) (by omega) h;omega
 have k0:w (i - 1)≠w (i+1):=fun h=>by
  have:=T.z6 hT qk (r:=i - 1) (s:=i+1) (by omega) (by omega) h;omega
 have vQ:eL≠d:=fun h=>Z4 (R6.symm.trans ((congrArg T.src h).trans Q2))
 have l6:eL≠T.α d:=fun h=>m2 (p5.symm.trans ((congrArg T.dst h).trans eC))
 have Uw:T.α eL≠d:=fun h=>m2 (P2.symm.trans ((congrArg T.src h).trans Q2))
 have qE:T.α eL≠T.α d:=fun h=>Q6 (P2.symm.trans ((congrArg T.src h).trans w1))
 have jS:eR≠d:=fun h=>aK (Y6.symm.trans ((congrArg T.src h).trans Q2))
 have Sn:eR≠T.α d:=fun h=>T9 (Y6.symm.trans ((congrArg T.src h).trans w1))
 have c9:T.α eR≠d:=fun h=>Z4 (R0.symm.trans ((congrArg T.src h).trans Q2))
 have gY:T.α eR≠T.α d:=fun h=>aK (U6.symm.trans ((congrArg T.dst h).trans eC))
 have cZ:eR≠eL:=fun h=>T9 (Y6.symm.trans ((congrArg T.src h).trans R6))
 have bD:eR≠T.α eL:=fun h =>
  k0 (P2.symm.trans ((congrArg T.src h).symm.trans Y6))
 have l1:T.α eR≠eL:=fun h=>k0 (p5.symm.trans ((congrArg T.dst h).symm.trans U6))
 have f9:T.α eR≠T.α eL:=fun h=>Q6 (P2.symm.trans ((congrArg T.src h).symm.trans R0))
 have n9:T.σ (T.α d)=eL:=by simp[eL,DartMap.φ]
 have uD:T.σ (T.α eR)=T.α d:=by
  have:T.σ (T.α eR)=T.φ eR:=rfl
  rw[this];change (T.φ ^ 2) dR=T.α d;exact k9
 have nu:3 ≤ T.qs u:=T.eN hT Zp u
 let m:=T.qs u - 3
 have rJ:T.qs u=m+3:=by omega
 let ys : ℕ → D:=fun t=>(T.σ ^ t) (T.α d)
 have jF:ys 0=T.α d:=rfl
 have g2:ys 1=eL:=by simpa[ys] using n9
 have R7:ys (m+2)=T.α eR:=by
  apply T.σ.injective
  have h1:T.σ (ys (m+2))=(T.σ ^ (m+3)) (T.α d):=by
   simp[ys,pow_succ',m9]
  rw[h1,← rJ,show u=T.src (T.α d) from rfl,(T.qt (T.α d)).1,uD]
 have bS : ∀ x:D,T.src x≠u → T.dst x≠u →
   x≠d ∧ x≠T.α d ∧ x≠eL ∧ x≠T.α eL ∧ x≠eR ∧ x≠T.α eR:=by
  intro x Zo hxt
  refine⟨fun h=>hxt (h ▸ u7),fun h=>Zo (h ▸ w1),
   fun h=>Zo (h ▸ R6),fun h=>hxt (h ▸ tL),
   fun h=>hxt (h ▸ kJ),fun h=>Zo (h ▸ R0)⟩
 have P4 : ∀ r,r ≤ k → r≠i →
   ds r≠d ∧ ds r≠T.α d ∧ ds r≠eL ∧ ds r≠T.α eL ∧ ds r≠eR ∧ ds r≠T.α eR:=by
  intro r Xo xx
  apply bS
  · rw[L7];exact Z4.symm
  · intro h;exact xx (T.z6 hT qk (by omega) (by omega) h)
 have nZ : ∀ r,r ≤ k → r≠i →
   T.α (ds r)≠d ∧ T.α (ds r)≠T.α d ∧ T.α (ds r)≠eL ∧
   T.α (ds r)≠T.α eL ∧ T.α (ds r)≠eR ∧ T.α (ds r)≠T.α eR:=by
  intro r Xo xx
  apply bS
  · intro h;exact xx (T.z6 hT qk (by omega) (by omega) h)
  · change T.src (T.α (T.α (ds r)))≠u;rw[T.α_sq,L7];exact Z4.symm
 have a9 : ∀ t,2 ≤ t → t ≤ m+1 →
   ys t≠d ∧ ys t≠T.α d ∧ ys t≠eL ∧ ys t≠T.α eL ∧ ys t≠eR ∧ ys t≠T.α eR:=by
  intro t ym htm
  have Pg:T.src (ys t)=u:=T.q4 t (T.α d)
  have mQ:T.dst (ys t)≠u:=fun h=>hT.2.1.1 (ys t) (Pg.trans h.symm)
  have Yt:ys t≠T.α d:=by
   rw[← jF];intro h
   have:=(T.ql (T.α d) (i:=t) (j:=0) (by change t < T.qs u;omega)
    (by change 0 < T.qs u;omega)).mp h
   omega
  have Wt:ys t≠eL:=by
   rw[← g2];intro h
   have:=(T.ql (T.α d) (i:=t) (j:=1) (by change t < T.qs u;omega)
    (by change 1 < T.qs u;omega)).mp h
   omega
  have Yx:ys t≠T.α eR:=by
   rw[← R7];intro h
   have:=(T.ql (T.α d) (i:=t) (j:=m+2) (by change t < T.qs u;omega)
    (by change m+2 < T.qs u;omega)).mp h
   omega
  exact⟨fun h=>mQ (h ▸ u7),Yt,Wt,
   fun h=>mQ (h ▸ tL),fun h=>mQ (h ▸ kJ),Yx⟩
 have dV:4 ≤ Fintype.card D:=by
  have Yi:Fintype.card T.Vert ≤ Fintype.card D :=
   Fintype.card_le_of_surjective T.src (fun v=>by
    induction v using Quotient.ind with | _ x=>exact⟨x,rfl⟩)
  rw[DartMap.V,qd] at Zp
  change 4 ≤ Fintype.card T.Vert at Zp
  omega
 let qh:=T.qy d
 obtain⟨y7,f6,Qu,Vz,J6,Wc,X0,mG⟩ :=
  T.wW d hT.1.1 (hT.2.1.1 d) dV
 have D7:qh.qj:=⟨y7,by have:=hT.1.2;dsimp only[qh];omega⟩
 have Mc:2 ≤ qh.V:=by dsimp only[qh];omega
 let zx:{x:D // x≠d ∧ x≠T.α d}:=⟨eL,vQ,l6⟩
 have xU:qh.src zx=qh.dst zx ∨ ∃ e:{x:D // x≠d ∧ x≠T.α d},
   e≠zx ∧ e≠qh.α zx ∧ qh.src e=qh.src zx ∧ qh.dst e=qh.dst zx:=by
  right
  have bP:=P4 (i - 1) (by omega) (by omega)
  refine⟨⟨dL,bP.1,bP.2.1⟩,fun h=>bP.2.2.1 (congrArg Subtype.val h),
   fun h=>bP.2.2.2.1 (congrArg Subtype.val h),?_,?_⟩
  ·
   rw[← X0,← X0,L7 (i - 1),R6]
   exact (mG A9 u).mpr (Or.inr (Or.inl ⟨Q2.symm,rfl⟩))
  ·
   change qh.src (qh.α ⟨dL,_⟩)=qh.src (qh.α zx)
   rw[← X0,← X0];exact congrArg J6 p5.symm
 let qi:=qh.qw zx
 obtain⟨E6,ze,d9,_⟩:=qh.kG zx D7 xU Mc
 have wJ:qi.V=qh.V:=by
  rw[DartMap.V,DartMap.V,qd,qd,Fintype.card_congr ze]
 have Ex:2 ≤ qi.V:=by omega
 let zu:{x:{y:D // y≠d ∧ y≠T.α d} // x≠zx ∧ x≠qh.α zx} :=
  ⟨⟨eR,jS,Sn⟩,
   fun h=>cZ (congrArg Subtype.val h),
   fun h=>bD (congrArg Subtype.val h)⟩
 have Tw:qi.src zu=qi.dst zu ∨
   ∃ e:{x:{y:D // y≠d ∧ y≠T.α d} // x≠zx ∧ x≠qh.α zx},
   e≠zu ∧ e≠qi.α zu ∧ qi.src e=qi.src zu ∧ qi.dst e=qi.dst zu:=by
  right
  have g7:=nZ (i+1) (by omega) (by omega)
  let uT:{x:{y:D // y≠d ∧ y≠T.α d} // x≠zx ∧ x≠qh.α zx} :=
   ⟨⟨T.α dR,g7.1,g7.2.1⟩,
    fun h=>g7.2.2.1 (congrArg Subtype.val h),
    fun h=>g7.2.2.2.1 (congrArg Subtype.val h)⟩
  refine⟨uT,fun h=>g7.2.2.2.2.1 (congrArg (fun z=>z.1.1) h),
   fun h=>g7.2.2.2.2.2 (congrArg (fun z=>z.1.1) h),?_,?_⟩
  ·
   apply ze.injective
   rw[d9,d9,← X0,← X0]
   exact congrArg J6 Y6.symm
  ·
   apply ze.injective
   change ze (qi.src (qi.α uT))=ze (qi.src (qi.α zu))
   rw[d9,d9,← X0,← X0]
   change J6 (T.src (T.α (T.α dR)))=J6 (T.src (T.α eR))
   rw[T.α_sq,L7 (i+1),R0]
   exact (mG A9 u).mpr (Or.inr (Or.inl ⟨Q2.symm,rfl⟩))
 let T' := qi.qw zu
 obtain⟨Xm,J1,St,_⟩:=qi.kG zu E6 Tw Ex
 let D' := {x:{y:{z:D // z≠d ∧ z≠T.α d} // y≠zx ∧ y≠qh.α zx} //
  x≠zu ∧ x≠qi.α zu}
 let A0:D' → D:=fun x=>x.1.1.1
 have G5:Function.Injective A0:=fun a b h =>
  Subtype.ext (Subtype.ext (Subtype.ext h))
 let B9 : ∀ (x:D),(x≠d ∧ x≠T.α d ∧ x≠eL ∧ x≠T.α eL ∧ x≠eR ∧ x≠T.α eR) → D' :=
  fun x hx=>⟨⟨⟨x,hx.1,hx.2.1⟩,
   fun h=>hx.2.2.1 (congrArg Subtype.val h),
   fun h=>hx.2.2.2.1 (congrArg Subtype.val h)⟩,
   fun h=>hx.2.2.2.2.1 (congrArg (fun z=>z.1.1) h),
   fun h=>hx.2.2.2.2.2 (congrArg (fun z=>z.1.1) h)⟩
 have z5 : ∀ x:D',
   A0 x≠d ∧ A0 x≠T.α d ∧ A0 x≠eL ∧ A0 x≠T.α eL ∧
   A0 x≠eR ∧ A0 x≠T.α eR:=fun x =>
  ⟨x.1.1.2.1,x.1.1.2.2,
  fun h=>x.1.2.1 (Subtype.ext h),fun h=>x.1.2.2 (Subtype.ext h),
  fun h=>x.2.1 (Subtype.ext (Subtype.ext h)),fun h=>x.2.2 (Subtype.ext (Subtype.ext h))⟩
 have aD : ∀ x:D',A0 (T'.α x)=T.α (A0 x):=fun _ => rfl
 let p:T.Vert → T'.Vert:=fun v=>J1.symm (ze.symm (J6 v))
 have Q8 : ∀ x:D',p (T.src (A0 x))=T'.src x:=fun x=>by
  dsimp only[p,A0]
  rw[X0,← d9,ze.symm_apply_apply,← St,J1.symm_apply_apply]
 have l0 : ∀ x:D',p (T.dst (A0 x))=T'.dst x:=fun x=>by
  change p (T.src (T.α (A0 x)))=T'.src (T'.α x)
  rw[← aD x,Q8]
 have T8 : ∀ a b:T.Vert,p a=p b ↔ a=b ∨ (a=A9 ∧ b=u) ∨ (a=u ∧ b=A9):=by
  intro a b
  have h1:p a=p b ↔ J6 a=J6 b:=by
   constructor
   · intro h;exact ze.symm.injective (J1.symm.injective h)
   · intro h;exact congrArg (fun z=>J1.symm (ze.symm z)) h
  rw[h1,mG,Q2,u7]
 have kn : T'.V+1=T.V:=by
  have Ym:T'.V=qi.V:=by
   rw[DartMap.V,DartMap.V,qd,qd,Fintype.card_congr J1]
  have pa : qh.V+1=T.V:=f6
  omega
 have P1:T'.zf:=by
  constructor
  ·
   intro x Q7
   rw[← Q8 x,← l0 x,T8] at Q7
   have hx:=z5 x
   rcases Q7 with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hT.2.1.1 (A0 x) h
   · exact hx.1 (hT.2.1.2 (A0 x) d (h1.trans Q2.symm) (h2.trans u7.symm))
   · exact hx.2.1 (hT.2.1.2 (A0 x) (T.α d) (h1.trans w1.symm) (h2.trans eC.symm))
  ·
   intro x y hs ht
   rw[← Q8 x,← Q8 y,T8] at hs
   rw[← l0 x,← l0 y,T8] at ht
   have hx:=z5 x
   have hy:=z5 y
   have dP : ∀ (a b:D'),T.src (A0 a)=A9 → T.src (A0 b)=u →
     T.dst (A0 a)=T.dst (A0 b) → False:=by
    intro a b ha hb bZ
    have Tp:T.graph.Adj A9 (T.dst (A0 a)) :=
     ⟨by rw[← ha];exact hT.2.1.1 (A0 a),A0 a,ha,rfl⟩
    obtain⟨j,hjd,Yh⟩:=(T.mN hT qk _).mp Tp
    have Fb:T.graph.Adj u (w j) :=
     ⟨by dsimp only[w,ds];rw[← hb,← Yh,bZ];exact hT.2.1.1 (A0 b),
      A0 b,hb,bZ.symm.trans Yh⟩
    have Nl:=hcontr j (by omega) Fb
    have vq:=z5 b
    rcases Nl with hjL | hjR
    ·
     have hB:j=i - 1:=by omega
     subst hB
     exact vq.2.2.1 (hT.2.1.2 (A0 b) eL (hb.trans R6.symm)
      ((bZ.symm.trans Yh).trans p5.symm))
    ·
     have hB:j=i+1:=by omega
     subst hB
     exact vq.2.2.2.2.2 (hT.2.1.2 (A0 b) (T.α eR) (hb.trans R0.symm)
      ((bZ.symm.trans Yh).trans U6.symm))
   rcases hs with hs0 | ⟨Zl,Zz⟩ | ⟨Zl,Zz⟩
   ·
    rcases ht with ht0 | ⟨ht1,ym⟩ | ⟨ht1,ym⟩
    · exact G5 (hT.2.1.2 (A0 x) (A0 y) hs0 ht0)
    ·
     exfalso;exact dP (T'.α x) (T'.α y) ht1 ym
      (by simpa[DartMap.dst,aD,T.α_sq] using hs0)
    ·
     exfalso;exact dP (T'.α y) (T'.α x) ym ht1
      (by simpa[DartMap.dst,aD,T.α_sq] using hs0.symm)
   ·
    rcases ht with ht0 | ⟨ht1,ym⟩ | ⟨ht1,ym⟩
    · exact (dP x y Zl Zz ht0).elim
    · exact (hT.2.1.1 (A0 x) (Zl.trans ht1.symm)).elim
    · exact (hx.1 (hT.2.1.2 (A0 x) d (Zl.trans Q2.symm) (ht1.trans u7.symm))).elim
   ·
    rcases ht with ht0 | ⟨ht1,ym⟩ | ⟨ht1,ym⟩
    · exact (dP y x Zz Zl ht0.symm).elim
    · exact (hx.2.1 (hT.2.1.2 (A0 x) (T.α d) (Zl.trans w1.symm) (ht1.trans eC.symm))).elim
    · exact (hT.2.1.1 (A0 x) (Zl.trans ht1.symm)).elim
 have w4 : ∀ z:{y:D // y≠d ∧ y≠T.α d},
   (qh.σ z).1 =
    if (if T.σ z.1=d then T.σ (T.α d) else if T.σ z.1=T.α d then T.σ d else T.σ z.1)=T.α d
    then T.σ d
    else (if T.σ z.1=d then T.σ (T.α d) else if T.σ z.1=T.α d then T.σ d else T.σ z.1):=by
  intro z
  change (E0 (T.σ * Equiv.swap d (T.α d)) d (T.α d) (T.α_ne d) z).1 = _
  rw[z7]
  have eS:(T.σ * Equiv.swap d (T.α d)) z.1=T.σ z.1:=by
   simp[m7 z.2.1 z.2.2]
  have Hb:(T.σ * Equiv.swap d (T.α d)) d=T.σ (T.α d):=by simp
  have Fd:(T.σ * Equiv.swap d (T.α d)) (T.α d)=T.σ d:=by simp
  have Wi:T.σ (T.α d)≠d:=by rw[n9];exact vQ
  have Fq:T.σ d≠d:=by rw[bW];exact (P4 (i+1) (by omega) (by omega)).1
  simp only[eS,Hb,Fd,if_neg Fq]
  by_cases h1:T.σ z.1=d
  · rw[if_pos h1,if_pos h1,if_neg (by rw[n9];exact l6)]
  ·
   rw[if_neg h1,if_neg h1]
   by_cases h2:T.σ z.1=T.α d
   · rw[if_pos h2];simp
   · rw[if_neg h2,if_neg h2]
 have tH:(qh.σ zx).1=T.σ eL:=by
  rw[w4 zx]
  have Wt:T.σ eL≠d:=fun h=>by
   have:T.src (T.σ eL)=T.src d:=congrArg T.src h
   rw[T.src_σ,R6,Q2] at this;exact Z4 this
  have Ww:T.σ eL≠T.α d:=by
   rw[← g2,← jF]
   change (T.σ ^ 2) (T.α d)≠(T.σ ^ 0) (T.α d)
   intro h
   have:=(T.ql (T.α d) (i:=2) (j:=0) (by change 2 < T.qs u;omega)
    (by change 0 < T.qs u;omega)).mp h
   omega
  simp[zx,Wt,Ww]
 have uW:(qh.σ ⟨T.α eR,c9,gY⟩).1=dR:=by
  rw[w4]
  have h1:T.σ (T.α eR)=T.α d:=uD
  have h2:T.α d≠d:=T.α_ne d
  simp[h1,h2,bW]
 let zo:D' := B9 qk (P4 0 (by omega) (by omega))
 have aC : ∀ x:D',
   T.σ (A0 x)≠d ∧ T.σ (A0 x)≠T.α d ∧ T.σ (A0 x)≠eL ∧
   T.σ (A0 x)≠T.α eL ∧ T.σ (A0 x)≠eR ∧ T.σ (A0 x)≠T.α eR →
   A0 (T'.σ x)=T.σ (A0 x):=by
  intro x hx
  have h1:(qh.σ x.1.1).1=T.σ (A0 x):=by
   rw[w4];simp[A0,hx.1,hx.2.1]
  have h2:(qi.σ x.1).1.1=T.σ (A0 x):=by
   change ((E0 qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1).1 = _
   have Wt:qh.σ x.1.1≠zx:=fun h=>hx.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
   have Ww:qh.σ x.1.1≠qh.α zx:=fun h=>hx.2.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
   have y9:(E0 qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1=qh.σ x.1.1:=by
    rw[z7];simp[Wt,Ww]
   rw[y9,h1]
  have h3:(T'.σ x).1.1.1=T.σ (A0 x):=by
   change (((E0 qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1 = _
   have Wt:qi.σ x.1≠zu:=fun h=>hx.2.2.2.2.1 (h2.symm.trans (congrArg (fun z=>z.1.1) h))
   have Ww:qi.σ x.1≠qi.α zu:=fun h=>hx.2.2.2.2.2 (h2.symm.trans (congrArg (fun z=>z.1.1) h))
   have y9:(E0 qi.σ zu (qi.α zu) (qi.α_ne zu) x).1=qi.σ x.1:=by
    rw[z7];simp[Wt,Ww]
   rw[y9,h2]
  exact h3
 have zU : ∀ x:D',A0 x=dL →
   A0 (T'.σ x)=if m=0 then dR else ys 2:=by
  intro x hx
  have h1:qh.σ x.1.1=zx:=by
   apply Subtype.ext;rw[w4]
   change _ = eL
   have:T.σ x.1.1.1=d:=by rw[show x.1.1.1=dL from hx];exact kK
   rw[if_pos this,if_neg (by rw[n9];exact l6),n9]
  have h2:(qi.σ x.1).1.1=T.σ eL:=by
   change ((E0 qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1).1 = _
   have lG:qh.σ zx≠qh.α zx:=fun h=>by
    have hv:T.σ eL=T.α eL:=tH.symm.trans (congrArg Subtype.val h)
    have:T.src (T.σ eL)=T.src (T.α eL):=congrArg T.src hv
    rw[T.src_σ,R6,P2] at this;exact Q6 this.symm
   rw[z7,if_pos h1,if_neg lG,tH]
  have vE:T.σ eL=ys 2:=by
   rw[← g2];simp[ys,pow_succ',m9]
  by_cases Xe:m=0
  ·
   rw[if_pos Xe]
   have Ti:T.σ eL=T.α eR:=by rw[vE,← R7,Xe]
   have Qf:qi.σ x.1=qi.α zu:=Subtype.ext (Subtype.ext (h2.trans Ti))
   have p2:(qi.σ (qi.α zu)).1.1=dR:=by
    change ((E0 qh.σ zx (qh.α zx) (qh.α_ne zx) (qi.α zu)).1).1=dR
    have f5:(qh.σ (qi.α zu).1).1=dR:=uW
    have N1:=P4 (i+1) (by omega) (by omega)
    have Wt:qh.σ (qi.α zu).1≠zx:=fun h=>N1.2.2.1 (f5.symm.trans (congrArg Subtype.val h))
    have Ww:qh.σ (qi.α zu).1≠qh.α zx:=fun h=>N1.2.2.2.1 (f5.symm.trans (congrArg Subtype.val h))
    have y9:(E0 qh.σ zx (qh.α zx) (qh.α_ne zx) (qi.α zu)).1=qh.σ (qi.α zu).1:=by
     rw[z7];simp[Wt,Ww]
    rw[y9,f5]
   have eT:qi.σ (qi.α zu)≠zu:=fun h =>
    (P4 (i+1) (by omega) (by omega)).2.2.2.2.1 (p2.symm.trans (congrArg (fun z=>z.1.1) h))
   change (((E0 qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1=dR
   rw[z7]
   simp[Qf,qi.α_ne zu,eT,p2]
  ·
   rw[if_neg Xe]
   have ue:=a9 2 (by omega) (by omega)
   have wx : (qi.σ x.1).1.1=ys 2:=h2.trans vE
   have Wt:qi.σ x.1≠zu:=fun h=>ue.2.2.2.2.1 (wx.symm.trans (congrArg (fun z=>z.1.1) h))
   have Ww:qi.σ x.1≠qi.α zu:=fun h=>ue.2.2.2.2.2 (wx.symm.trans (congrArg (fun z=>z.1.1) h))
   change (((E0 qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1=ys 2
   rw[z7];simp[Wt,Ww,wx]
 have Kd : ∀ (xr:1 ≤ m) (x:D'),A0 x=ys (m+1) → A0 (T'.σ x)=dR:=by
  intro xr x hx
  have Fp:T.σ (A0 x)=T.α eR:=by
   rw[hx,← R7];simp[ys,pow_succ',m9]
  have h1:(qh.σ x.1.1).1=T.α eR:=by
   rw[w4]
   rw[show T.σ x.1.1.1=T.α eR from Fp,if_neg c9,if_neg gY,if_neg gY]
  have h2:qi.σ x.1=qi.α zu:=by
   apply Subtype.ext;apply Subtype.ext
   change ((E0 qh.σ zx (qh.α zx) (qh.α_ne zx) x.1).1).1=T.α eR
   have Wt:qh.σ x.1.1≠zx:=fun h=>l1 (h1.symm.trans (congrArg Subtype.val h))
   have Ww:qh.σ x.1.1≠qh.α zx:=fun h=>f9 (h1.symm.trans (congrArg Subtype.val h))
   rw[z7];simp[Wt,Ww,h1]
  have p2:(qi.σ (qi.α zu)).1.1=dR:=by
   change ((E0 qh.σ zx (qh.α zx) (qh.α_ne zx) (qi.α zu)).1).1=dR
   have f5:(qh.σ (qi.α zu).1).1=dR:=uW
   have N1:=P4 (i+1) (by omega) (by omega)
   have Wt:qh.σ (qi.α zu).1≠zx:=fun h=>N1.2.2.1 (f5.symm.trans (congrArg Subtype.val h))
   have Ww:qh.σ (qi.α zu).1≠qh.α zx:=fun h=>N1.2.2.2.1 (f5.symm.trans (congrArg Subtype.val h))
   rw[z7];simp[Wt,Ww,f5]
  have eT:qi.σ (qi.α zu)≠zu:=fun h =>
   (P4 (i+1) (by omega) (by omega)).2.2.2.2.1 (p2.symm.trans (congrArg (fun z=>z.1.1) h))
  change (((E0 qi.σ zu (qi.α zu) (qi.α_ne zu) x).1).1).1=dR
  rw[z7]
  simp[h2,qi.α_ne zu,eT,p2]
 have U0 : ∀ r,r ≤ k - 1+m →
   A0 ((T'.σ ^ r) zo) =
    if r ≤ i - 1 then ds r
    else if r < i+m then ys (r - i+2)
    else ds (r+1 - m):=by
  intro r
  induction r with
  | zero=>intro _;simp[zo,B9,A0,ds]
  | succ r ih =>
   intro hr
   rw[pow_succ',m9]
   have L0:=ih (by omega)
   by_cases h1:r+1 ≤ i - 1
   ·
    rw[if_pos h1];rw[if_pos (by omega)] at L0
    have zs:T.σ (A0 ((T'.σ ^ r) zo))=ds (r+1):=by
     rw[L0];simp[ds,pow_succ',m9]
    rw[aC _ (by rw[zs];exact P4 (r+1) (by omega) (by omega)),zs]
   ·
    by_cases h2:r=i - 1
    ·
     rw[if_neg h1]
     rw[if_pos (by omega)] at L0
     rw[zU _ (by simpa[h2,dL] using L0)]
     by_cases Xe:m=0
     ·
      rw[if_pos Xe,if_neg (by omega)]
      simp[dR,show r+1+1 - m=i+1 by omega]
     ·
      rw[if_neg Xe,if_pos (by omega)]
      simp[show r+1 - i+2=2 by omega]
    ·
     by_cases h3:r+1 < i+m
     ·
      rw[if_neg h1,if_pos h3]
      rw[if_neg (by omega),if_pos (by omega)] at L0
      have zs:T.σ (A0 ((T'.σ ^ r) zo))=ys (r+1 - i+2):=by
       rw[L0,show r+1 - i+2=(r - i+2)+1 by omega]
       simp[ys,pow_succ',m9]
      rw[aC _ (by rw[zs];exact a9 _ (by omega) (by omega)),zs]
     ·
      by_cases h4:r+1=i+m
      ·
       rw[if_neg h1,if_neg h3]
       have xr:1 ≤ m:=by omega
       rw[if_neg (by omega),if_pos (by omega)] at L0
       rw[Kd xr _ (by simpa[show r - i+2=m+1 by omega] using L0)]
       simp[dR,show r+1+1 - m=i+1 by omega]
      ·
       rw[if_neg h1,if_neg h3]
       rw[if_neg (by omega),if_neg (by omega)] at L0
       have zs:T.σ (A0 ((T'.σ ^ r) zo))=ds (r+1+1 - m):=by
        rw[L0,show r+1+1 - m=(r+1 - m)+1 by omega]
        simp[ds,pow_succ',m9]
       rw[aC _ (by rw[zs];exact P4 _ (by omega) (by omega)),zs]
 have Gk:(T'.σ ^ (k+m)) zo=zo:=by
  apply G5
  rw[show k+m=(k - 1+m)+1 by omega,pow_succ',m9]
  have pH:=U0 (k - 1+m) le_rfl
  rw[if_neg (by omega),if_neg (by omega),show k - 1+m+1 - m=k by omega] at pH
  have zs:T.σ (A0 ((T'.σ ^ (k - 1+m)) zo))=qk:=by
   rw[pH]
   have h1:T.σ (ds k)=(T.σ ^ (k+1)) qk:=by simp[ds,pow_succ',m9]
   rw[h1,show k+1=T.qs (T.src qk) by omega]
   exact (T.qt qk).1
  rw[aC _ (by rw[zs];exact P4 0 (by omega) (by omega)),zs]
 have Gv : ∀ r,0 < r → r < k+m → (T'.σ ^ r) zo≠zo:=by
  intro r vz hrlt Wq
  have hv:=congrArg A0 Wq
  rw[U0 r (by omega)] at hv
  change _ = qk at hv
  by_cases h1:r ≤ i - 1
  ·
   rw[if_pos h1] at hv
   have:=(T.ql qk (i:=r) (j:=0) (by omega) (by omega)).mp hv
   omega
  ·
   by_cases h2:r < i+m
   ·
    rw[if_neg h1,if_pos h2] at hv
    have:=congrArg T.src hv
    rw[T.q4] at this
    exact Z4 this
   ·
    rw[if_neg h1,if_neg h2] at hv
    have:=(T.ql qk (i:=r+1 - m) (j:=0) (by omega) (by omega)).mp hv
    omega
 have Uj:T'.qs (T'.src zo)=k+m:=by
  obtain⟨hp,hm'⟩:=T'.qt zo
  have Xr:=T'.z8 (T'.src zo)
  by_contra Ws
  rcases lt_or_gt_of_ne Ws with Xh | Zb
  · exact Gv _ Xr Xh hp
  · exact hm' (k+m) (by omega) Zb Gk
 let aL:=T.φ (T.α eL)
 let bL:=(T.φ ^ 2) (T.α eL)
 let aR:=T.φ (T.α eR)
 let bR:=(T.φ ^ 2) (T.α eR)
 have Hy:aL=T.σ eL:=by simp[aL,DartMap.φ,T.α_sq]
 have J7:aL=ys 2:=by
  rw[Hy,← g2];simp[ys,pow_succ',m9]
 have U4:T.φ bL=T.α eL:=by
  dsimp only[bL];rw[← m9,← pow_succ'];exact hT.2.2 (T.α eL)
 have S9:T.φ bR=T.α eR:=by
  dsimp only[bR];rw[← m9,← pow_succ'];exact hT.2.2 (T.α eR)
 have bG:T.φ (T.α dL)=d:=by
  rw[← kK];simp[DartMap.φ,T.α_sq]
 have aQ:T.φ d=eL:=rfl
 have cQ:T.φ eL=T.α dL:=x0
 have eP:T.φ dR=eR:=rfl
 have cJ:T.φ eR=T.α d:=k9
 have g8:T.φ (T.α d)=dR:=by rw[← bW];simp[DartMap.φ,T.α_sq]
 have W2:bL≠d ∧ bL≠T.α d ∧ bL≠eL ∧ bL≠T.α eL ∧ bL≠eR ∧ bL≠T.α eR:=by
  apply bS
  ·
   have h1:T.src bL=T.dst aL:=by rw[← T.src_φ aL];rfl
   rw[h1,J7]
   intro h;exact hT.2.1.1 (ys 2) ((T.q4 2 (T.α d)).trans h.symm)
  · rw[← T.src_φ bL,U4,P2];exact Q6
 have Y1:aR≠d ∧ aR≠T.α d ∧ aR≠eL ∧ aR≠T.α eL ∧ aR≠eR ∧ aR≠T.α eR:=by
  apply bS
  · rw[T.src_φ,U6];exact T9
  ·
   rw[← T.src_φ aR]
   have h1:T.src (T.φ aR)≠T.dst (T.φ aR):=hT.2.1.1 (T.φ aR)
   change T.src bR≠u
   have h2:T.dst bR=u:=by rw[← T.src_φ bR,S9,R0]
   rw[← h2];exact hT.2.1.1 bR
 have Up:1 ≤ m →
   bR≠d ∧ bR≠T.α d ∧ bR≠eL ∧ bR≠T.α eL ∧ bR≠eR ∧ bR≠T.α eR:=by
  intro xr
  have Ki:T.α bR=ys (m+1):=by
   apply T.σ.injective
   have h1:T.σ (T.α bR)=T.α eR:=by change T.φ bR=T.α eR;exact S9
   have h2:T.σ (ys (m+1))=T.α eR:=by
    rw[← R7];simp[ys,pow_succ',m9]
   exact h1.trans h2.symm
  have wu:=a9 (m+1) (by omega) (by omega)
  rw[← Ki] at wu
  exact⟨fun h=>wu.2.1 (by rw[h]),fun h=>wu.1 (by rw[h,T.α_sq]),
   fun h=>wu.2.2.2.1 (by rw[h]),fun h=>wu.2.2.1 (by rw[h,T.α_sq]),
   fun h=>wu.2.2.2.2.2 (by rw[h]),fun h=>wu.2.2.2.2.1 (by rw[h,T.α_sq])⟩
 have X2:=nZ (i - 1) (by omega) (by omega)
 have N1:=P4 (i+1) (by omega) (by omega)
 have eU : ∀ z:{y:D // y≠d ∧ y≠T.α d},
   (qh.φ z).1=if z.1=T.α dL then eL else if z.1=eR then dR else T.φ z.1:=by
  intro z
  rw[T.nM d,z7]
  by_cases h1:z.1=T.α dL
  · rw[if_pos h1,h1,bG,if_pos rfl,if_neg l6,aQ]
  ·
   have Gl:T.φ z.1≠d:=fun h=>h1 (T.φ.injective (h.trans bG.symm))
   rw[if_neg h1,if_neg Gl]
   by_cases h2:z.1=eR
   · rw[if_pos h2,h2,cJ,if_pos rfl,g8,if_neg N1.1]
   ·
    have Gc:T.φ z.1≠T.α d:=fun h=>h2 (T.φ.injective (h.trans cJ.symm))
    rw[if_neg h2,if_neg Gc]
 have fC : ∀ z:{y:{w:D // w≠d ∧ w≠T.α d} // y≠zx ∧ y≠qh.α zx},
   (qi.φ z).1.1 =
    if z.1.1=T.α dL then aL
    else if z.1.1=bL then T.α dL
    else if z.1.1=eR then dR
    else T.φ z.1.1:=by
  intro z
  have ve:qi.φ = E0 (qh.φ * Equiv.swap zx (qh.α zx)) zx (qh.α zx) (qh.α_ne zx):=by
   convert qh.aH zx
  rw[ve]
  have eS:(qh.φ * Equiv.swap zx (qh.α zx)) z.1=qh.φ z.1:=by
   simp[m7 z.2.1 z.2.2]
  have Lz:(qh.φ * Equiv.swap zx (qh.α zx)) zx=qh.φ (qh.α zx):=by simp
  have Bp:(qh.φ * Equiv.swap zx (qh.α zx)) (qh.α zx)=qh.φ zx:=by simp
  have vN:(qh.φ zx).1=T.α dL:=by
   rw[eU];simp[zx,cZ.symm,cQ]
  have tJ:(qh.φ (qh.α zx)).1=aL:=by
   rw[eU]
   change (if T.α eL=T.α dL then eL else if T.α eL=eR then dR else T.φ (T.α eL))=aL
   rw[if_neg X2.2.2.2.1.symm,if_neg bD.symm]
  have Vo:aL≠eL:=by
   rw[J7,← g2]
   intro h
   have:=(T.ql (T.α d) (i:=2) (j:=1)
    (by change 2 < T.qs u;omega) (by change 1 < T.qs u;omega)).mp h
   omega
  have Gq:aL≠T.α eL:=fun h=>by
   have:T.src aL=T.src (T.α eL):=congrArg T.src h
   rw[J7,T.q4,P2] at this;exact Q6 this.symm
  have p4:(qh.φ z.1).1=if z.1.1=T.α dL then eL else if z.1.1=eR then dR else T.φ z.1.1 :=
   eU z.1
  rw[z7]
  simp only[eS,Lz,Bp]
  by_cases h1:z.1.1=T.α dL
  ·
   rw[if_pos h1]
   have pl:qh.φ z.1=zx:=Subtype.ext (by rw[p4,if_pos h1])
   have Ws:qh.φ (qh.α zx)≠qh.α zx:=fun h=>Gq (tJ.symm.trans (congrArg Subtype.val h))
   rw[if_pos pl,if_neg Ws,tJ]
  ·
   rw[if_neg h1]
   have Dt:qh.φ z.1≠zx:=by
    intro h
    have hv:=p4.symm.trans (congrArg Subtype.val h)
    rw[if_neg h1] at hv
    by_cases he:z.1.1=eR
    · rw[if_pos he] at hv;exact N1.2.2.1 hv
    ·
     rw[if_neg he] at hv
     exact z.1.2.1 (T.φ.injective (hv.trans aQ.symm))
   rw[if_neg Dt]
   by_cases h2:z.1.1=bL
   ·
    rw[if_pos h2]
    have Md:bL≠eR:=W2.2.2.2.2.1
    have hmα : qh.φ z.1=qh.α zx:=Subtype.ext (by
     rw[p4,if_neg h1,if_neg (h2 ▸ Md),h2,U4];rfl)
    have Rl:qh.φ zx≠zx:=fun h=>X2.2.2.1 (vN.symm.trans (congrArg Subtype.val h))
    rw[if_pos hmα,if_neg Rl,vN]
   ·
    rw[if_neg h2]
    have lG:qh.φ z.1≠qh.α zx:=by
     intro h
     have hv:=p4.symm.trans (congrArg Subtype.val h)
     rw[if_neg h1] at hv
     by_cases he:z.1.1=eR
     · rw[if_pos he] at hv;exact N1.2.2.2.1 hv
     ·
      rw[if_neg he] at hv
      exact h2 (T.φ.injective (hv.trans U4.symm))
    rw[if_neg lG,p4,if_neg h1]
 have zn : ∀ x:D',
   A0 (T'.φ x) =
    if m=0 then
     if A0 x=T.α dL then dR
     else if A0 x=dR then bL
     else if A0 x=bL then T.α dL
     else T.φ (A0 x)
    else
     if A0 x=T.α dL then aL
     else if A0 x=bL then T.α dL
     else if A0 x=dR then aR
     else if A0 x=bR then dR
     else T.φ (A0 x):=by
  intro x
  have ve:T'.φ = E0 (qi.φ * Equiv.swap zu (qi.α zu)) zu (qi.α zu) (qi.α_ne zu):=by
   convert qi.aH zu
  rw[ve]
  have En:(qi.φ * Equiv.swap zu (qi.α zu)) x.1=qi.φ x.1:=by
   simp[m7 x.2.1 x.2.2]
  have Ak:(qi.φ * Equiv.swap zu (qi.α zu)) zu=qi.φ (qi.α zu):=by simp
  have Cs:(qi.φ * Equiv.swap zu (qi.α zu)) (qi.α zu)=qi.φ zu:=by simp
  have jD:(qi.φ zu).1.1=dR:=by
   rw[fC]
   change (if eR=T.α dL then aL else if eR=bL then T.α dL else if eR=eR then dR else T.φ eR)=dR
   rw[if_neg X2.2.2.2.2.1.symm,if_neg W2.2.2.2.2.1.symm,if_pos rfl]
  have fK:(qi.φ (qi.α zu)).1.1=aR:=by
   rw[fC]
   change (if T.α eR=T.α dL then aL else if T.α eR=bL then T.α dL else if T.α eR=eR then dR else T.φ (T.α eR))=aR
   rw[if_neg X2.2.2.2.2.2.symm,if_neg W2.2.2.2.2.2.symm,if_neg (T.α_ne eR)]
  have M2:(qi.φ x.1).1.1 =
    if A0 x=T.α dL then aL else if A0 x=bL then T.α dL else T.φ (A0 x):=by
   have h:=fC x.1
   rw[if_neg (z5 x).2.2.2.2.1] at h
   exact h
  have U2:T.α dL≠bL:=fun h=>by
   have:T.dst (T.α dL)=T.dst bL:=congrArg T.dst h
   have h1:T.dst (T.α dL)=A9:=by change T.src (T.α (T.α dL))=A9;rw[T.α_sq];exact L7 (i - 1)
   have h2:T.dst bL=w (i - 1):=by rw[← T.src_φ bL,U4,P2]
   rw[h1,h2] at this;exact m2 this.symm
  have Q9:T.α dL≠dR:=fun h=>by
   have:T.src (T.α dL)=T.src dR:=congrArg T.src h
   rw[L7] at this;exact m2 this
  have R5:dR≠bL:=fun h=>by
   have:T.dst dR=T.dst bL:=congrArg T.dst h
   have h2:T.dst bL=w (i - 1):=by rw[← T.src_φ bL,U4,P2]
   rw[h2] at this;exact k0 this.symm
  have e9:qi.φ x.1=zu ↔ A0 x=dR:=by
   constructor
   ·
    intro h
    have hv:=M2.symm.trans (congrArg (fun z=>z.1.1) h)
    by_cases h1:A0 x=T.α dL
    ·
     rw[if_pos h1] at hv
     have:T.src aL=T.src eR:=congrArg T.src hv
     rw[J7,T.q4,Y6] at this;exact (T9 this.symm).elim
    ·
     rw[if_neg h1] at hv
     by_cases h2:A0 x=bL
     · rw[if_pos h2] at hv;exact (X2.2.2.2.2.1 hv).elim
     · rw[if_neg h2] at hv;exact T.φ.injective (hv.trans eP.symm)
   ·
    intro h
    apply Subtype.ext;apply Subtype.ext
    rw[M2,if_neg (h ▸ Q9.symm),if_neg (h ▸ R5),h,eP]
  dsimp only[A0]
  rw[z7]
  simp only[En,Ak,Cs]
  have wC:qi.φ zu≠zu:=fun h=>N1.2.2.2.2.1 (jD.symm.trans (congrArg (fun z=>z.1.1) h))
  have rT:qi.φ (qi.α zu)≠qi.α zu:=fun h =>
   Y1.2.2.2.2.2 (fK.symm.trans (congrArg (fun z=>z.1.1) h))
  by_cases Xe:m=0
  ·
   rw[if_pos Xe]
   have P7:aL=T.α eR:=by rw[J7,← R7,Xe]
   have c7:aR=bL:=by
    dsimp only[aR,bL];rw[← P7,show aL=T.φ (T.α eL) from rfl]
    simp[pow_succ',m9]
   by_cases h1:A0 x=T.α dL
   ·
    rw[if_pos h1]
    have Wt:qi.φ x.1≠zu:=fun h=>Q9 (h1.symm.trans (e9.mp h))
    have mh:qi.φ x.1=qi.α zu:=Subtype.ext (Subtype.ext (by rw[M2,if_pos h1,P7];rfl))
    rw[if_neg Wt,if_pos mh,if_neg wC,jD]
   ·
    rw[if_neg h1]
    by_cases h2:A0 x=dR
    · rw[if_pos h2,if_pos (e9.mpr h2),if_neg rT,fK,c7]
    ·
     rw[if_neg h2,if_neg (fun h=>h2 (e9.mp h))]
     by_cases h3:A0 x=bL
     ·
      rw[if_pos h3]
      have Ww:qi.φ x.1≠qi.α zu:=fun h =>
       X2.2.2.2.2.2 ((by rw[M2,if_neg h1,if_pos h3]:(qi.φ x.1).1.1=T.α dL).symm.trans
        (congrArg (fun z=>z.1.1) h))
      rw[if_neg Ww,M2,if_neg h1,if_pos h3]
     ·
      rw[if_neg h3]
      have Ww:qi.φ x.1≠qi.α zu:=fun h=>by
       have hv:=(by rw[M2,if_neg h1,if_neg h3]:(qi.φ x.1).1.1=T.φ (A0 x)).symm.trans
        (congrArg (fun z=>z.1.1) h)
       have V3:A0 x=T.α eL:=T.φ.injective (hv.trans P7.symm)
       exact (z5 x).2.2.2.1 V3
      rw[if_neg Ww,M2,if_neg h1,if_neg h3]
  ·
   rw[if_neg Xe]
   have xr:1 ≤ m:=by omega
   have b8:=a9 2 (by omega) (by omega)
   rw[← J7] at b8
   by_cases h1:A0 x=T.α dL
   ·
    rw[if_pos h1]
    have Wt:qi.φ x.1≠zu:=fun h=>Q9 (h1.symm.trans (e9.mp h))
    have Ww:qi.φ x.1≠qi.α zu:=fun h =>
     b8.2.2.2.2.2 ((by rw[M2,if_pos h1]:(qi.φ x.1).1.1=aL).symm.trans
      (congrArg (fun z=>z.1.1) h))
    rw[if_neg Wt,if_neg Ww,M2,if_pos h1]
   ·
    rw[if_neg h1]
    by_cases h2:A0 x=bL
    ·
     rw[if_pos h2]
     have Wt:qi.φ x.1≠zu:=fun h=>R5 ((e9.mp h).symm.trans h2)
     have Ww:qi.φ x.1≠qi.α zu:=fun h =>
      X2.2.2.2.2.2 ((by rw[M2,if_neg h1,if_pos h2]:(qi.φ x.1).1.1=T.α dL).symm.trans
       (congrArg (fun z=>z.1.1) h))
     rw[if_neg Wt,if_neg Ww,M2,if_neg h1,if_pos h2]
    ·
     rw[if_neg h2]
     by_cases h3:A0 x=dR
     · rw[if_pos h3,if_pos (e9.mpr h3),if_neg rT,fK]
     ·
      rw[if_neg h3,if_neg (fun h=>h3 (e9.mp h))]
      by_cases h4:A0 x=bR
      ·
       rw[if_pos h4]
       have hmα : qi.φ x.1=qi.α zu:=Subtype.ext (Subtype.ext (by
        rw[M2,if_neg h1,if_neg h2,h4,S9];rfl))
       rw[if_pos hmα,if_neg wC,jD]
      ·
       rw[if_neg h4]
       have Ww:qi.φ x.1≠qi.α zu:=fun h=>by
        have hv:=(by rw[M2,if_neg h1,if_neg h2]:(qi.φ x.1).1.1=T.φ (A0 x)).symm.trans
         (congrArg (fun z=>z.1.1) h)
        exact h4 (T.φ.injective (hv.trans S9.symm))
       rw[if_neg Ww,M2,if_neg h1,if_neg h2]
 have U2:T.α dL≠bL:=fun h=>by
  have:T.dst (T.α dL)=T.dst bL:=congrArg T.dst h
  have h1:T.dst (T.α dL)=A9:=by change T.src (T.α (T.α dL))=A9;rw[T.α_sq];exact L7 (i - 1)
  have h2:T.dst bL=w (i - 1):=by rw[← T.src_φ bL,U4,P2]
  rw[h1,h2] at this;exact m2 this.symm
 have Q9:T.α dL≠dR:=fun h=>by
  have:T.src (T.α dL)=T.src dR:=congrArg T.src h
  rw[L7] at this;exact m2 this
 have R5:dR≠bL:=fun h=>by
  have:T.dst dR=T.dst bL:=congrArg T.dst h
  have h2:T.dst bL=w (i - 1):=by rw[← T.src_φ bL,U4,P2]
  rw[h2] at this;exact k0 this.symm
 have aF:T.φ aL=bL:=by simp[aL,bL,pow_succ',m9]
 have bV:T.φ aR=bR:=by simp[aR,bR,pow_succ',m9]
 have Qh : ∀ x:D',(T'.φ ^ 3) x=x:=by
  intro x
  apply G5
  change A0 (T'.φ (T'.φ (T'.φ x)))=A0 x
  by_cases Xe:m=0
  ·
   by_cases h1:A0 x=T.α dL
   ·
    have s1:A0 (T'.φ x)=dR:=by rw[zn,if_pos Xe,if_pos h1]
    have s2:A0 (T'.φ (T'.φ x))=bL:=by
     rw[zn,if_pos Xe,if_neg (s1 ▸ Q9.symm),if_pos s1]
    rw[zn,if_pos Xe,if_neg (s2 ▸ U2.symm),if_neg (s2 ▸ R5.symm),
     if_pos s2,h1]
   ·
    by_cases h2:A0 x=dR
    ·
     have s1:A0 (T'.φ x)=bL:=by rw[zn,if_pos Xe,if_neg h1,if_pos h2]
     have s2:A0 (T'.φ (T'.φ x))=T.α dL:=by
      rw[zn,if_pos Xe,if_neg (s1 ▸ U2.symm),if_neg (s1 ▸ R5.symm),if_pos s1]
     rw[zn,if_pos Xe,if_pos s2,h2]
    ·
     by_cases h3:A0 x=bL
     ·
      have s1:A0 (T'.φ x)=T.α dL:=by rw[zn,if_pos Xe,if_neg h1,if_neg h2,if_pos h3]
      have s2:A0 (T'.φ (T'.φ x))=dR:=by rw[zn,if_pos Xe,if_pos s1]
      rw[zn,if_pos Xe,if_neg (s2 ▸ Q9.symm),if_pos s2,h3]
     ·
      have e3 : ∀ y:D',A0 y≠T.α dL → A0 y≠dR → A0 y≠bL →
        A0 (T'.φ y)=T.φ (A0 y) ∧
        A0 (T'.φ y)≠T.α dL ∧ A0 (T'.φ y)≠dR ∧ A0 (T'.φ y)≠bL:=by
       intro y Xu yv hy3
       have Xd:A0 (T'.φ y)=T.φ (A0 y):=by
        rw[zn,if_pos Xe,if_neg Xu,if_neg yv,if_neg hy3]
       have P7:aL=T.α eR:=by rw[J7,← R7,Xe]
       have c7:aR=bL:=by
        dsimp only[aR,bL];rw[← P7];simp[aL,pow_succ',m9]
       refine⟨Xd,?_,?_,?_⟩
       · rw[Xd];intro h;exact (z5 y).2.2.1 (T.φ.injective (h.trans cQ.symm))
       · rw[Xd];intro h;exact (z5 y).2.1 (T.φ.injective (h.trans g8.symm))
       · rw[Xd,← c7];intro h;exact (z5 y).2.2.2.2.2 (T.φ.injective h)
      obtain⟨s1,n11,n12,n13⟩:=e3 x h1 h2 h3
      obtain⟨s2,n21,n22,n23⟩:=e3 (T'.φ x) n11 n12 n13
      obtain⟨s3,_,_,_⟩:=e3 (T'.φ (T'.φ x)) n21 n22 n23
      rw[s3,s2,s1];exact T.wA hT (A0 x)
  ·
   have xr:1 ≤ m:=by omega
   have rE:aL≠T.α dL:=fun h=>by
    have:T.src aL=T.src (T.α dL):=congrArg T.src h
    rw[J7,T.q4] at this;exact Q6 this.symm
   have fU:aL≠bL:=fun h=>by
    have:T.src aL=T.src bL:=congrArg T.src h
    rw[J7,T.q4] at this
    have h1:T.src bL=T.dst (ys 2):=by rw[← J7,← T.src_φ aL];rfl
    rw[h1] at this;exact hT.2.1.1 (ys 2) ((T.q4 2 (T.α d)).trans this)
   have hU:aL≠dR:=fun h=>by
    have:T.src aL=T.src dR:=congrArg T.src h
    rw[J7,T.q4,L7] at this;exact Z4 this
   have hC:aL≠bR:=fun h=>by
    have:T.src aL=T.src bR:=congrArg T.src h
    rw[J7,T.q4] at this
    have Yu:T.dst bR=u:=by rw[← T.src_φ bR,S9,R0]
    exact hT.2.1.1 bR (this.symm.trans Yu.symm)
   have uL:aR≠T.α dL:=fun h=>by
    have:T.src aR=T.src (T.α dL):=congrArg T.src h
    rw[T.src_φ,U6] at this;exact k0 this.symm
   have pK:aR≠bL:=fun h=>by
    have:T.src aR=T.src bL:=congrArg T.src h
    rw[T.src_φ,U6] at this
    have h1:T.src bL=T.dst (ys 2):=by rw[← J7,← T.src_φ aL];rfl
    rw[h1] at this
    have Mu:ys 2=T.α eR:=hT.2.1.2 (ys 2) (T.α eR)
     ((T.q4 2 (T.α d)).trans R0.symm) (this.symm.trans U6.symm)
    exact (a9 2 (by omega) (by omega)).2.2.2.2.2 Mu
   have vP:aR≠dR:=fun h=>by
    have:T.src aR=T.src dR:=congrArg T.src h
    rw[T.src_φ,U6,L7] at this;exact aK this
   have jZ:aR≠bR:=fun h=>by
    have:T.dst aR=T.dst bR:=congrArg T.dst h
    have h1:T.dst aR=T.src bR:=by rw[← T.src_φ aR];rfl
    rw[h1] at this;exact hT.2.1.1 bR this
   have rU:bR≠T.α dL:=fun h=>by
    have:T.dst bR=T.dst (T.α dL):=congrArg T.dst h
    have h1:T.dst bR=u:=by rw[← T.src_φ bR,S9,R0]
    have h2:T.dst (T.α dL)=A9:=by change T.src (T.α (T.α dL))=A9;rw[T.α_sq];exact L7 (i - 1)
    rw[h1,h2] at this;exact Z4 this
   have wQ:bR≠bL:=fun h=>by
    have:T.dst bR=T.dst bL:=congrArg T.dst h
    have h1:T.dst bR=u:=by rw[← T.src_φ bR,S9,R0]
    have h2:T.dst bL=w (i - 1):=by rw[← T.src_φ bL,U4,P2]
    rw[h1,h2] at this;exact Q6 this.symm
   have sL:bR≠dR:=fun h=>by
    have:T.dst bR=T.dst dR:=congrArg T.dst h
    have h1:T.dst bR=u:=by rw[← T.src_φ bR,S9,R0]
    rw[h1] at this;exact T9 this.symm
   by_cases h1:A0 x=T.α dL
   ·
    have s1:A0 (T'.φ x)=aL:=by rw[zn,if_neg Xe,if_pos h1]
    have s2:A0 (T'.φ (T'.φ x))=bL:=by
     rw[zn,if_neg Xe,if_neg (s1 ▸ rE),if_neg (s1 ▸ fU),
      if_neg (s1 ▸ hU),if_neg (s1 ▸ hC),s1,aF]
    rw[zn,if_neg Xe,if_neg (s2 ▸ U2.symm),if_pos s2,h1]
   ·
    by_cases h2:A0 x=aL
    ·
     have s1:A0 (T'.φ x)=bL:=by
      rw[zn,if_neg Xe,if_neg h1,if_neg (h2 ▸ fU),
       if_neg (h2 ▸ hU),if_neg (h2 ▸ hC),h2,aF]
     have s2:A0 (T'.φ (T'.φ x))=T.α dL:=by
      rw[zn,if_neg Xe,if_neg (s1 ▸ U2.symm),if_pos s1]
     rw[zn,if_neg Xe,if_pos s2,h2]
    ·
     by_cases h3:A0 x=bL
     ·
      have s1:A0 (T'.φ x)=T.α dL:=by rw[zn,if_neg Xe,if_neg h1,if_pos h3]
      have s2:A0 (T'.φ (T'.φ x))=aL:=by rw[zn,if_neg Xe,if_pos s1]
      rw[zn,if_neg Xe,if_neg (s2 ▸ rE),if_neg (s2 ▸ fU),
       if_neg (s2 ▸ hU),if_neg (s2 ▸ hC),s2,aF,h3]
     ·
      by_cases h4:A0 x=dR
      ·
       have s1:A0 (T'.φ x)=aR:=by rw[zn,if_neg Xe,if_neg h1,if_neg h3,if_pos h4]
       have s2:A0 (T'.φ (T'.φ x))=bR:=by
        rw[zn,if_neg Xe,if_neg (s1 ▸ uL),if_neg (s1 ▸ pK),
         if_neg (s1 ▸ vP),if_neg (s1 ▸ jZ),s1,bV]
       rw[zn,if_neg Xe,if_neg (s2 ▸ rU),if_neg (s2 ▸ wQ),
        if_neg (s2 ▸ sL),if_pos s2,h4]
      ·
       by_cases h5:A0 x=aR
       ·
        have s1:A0 (T'.φ x)=bR:=by
         rw[zn,if_neg Xe,if_neg h1,if_neg h3,if_neg h4,
          if_neg (h5 ▸ jZ),h5,bV]
        have s2:A0 (T'.φ (T'.φ x))=dR:=by
         rw[zn,if_neg Xe,if_neg (s1 ▸ rU),if_neg (s1 ▸ wQ),
          if_neg (s1 ▸ sL),if_pos s1]
        rw[zn,if_neg Xe,if_neg (s2 ▸ Q9.symm),if_neg (s2 ▸ R5),
         if_pos s2,h5]
       ·
        by_cases h6:A0 x=bR
        ·
         have s1:A0 (T'.φ x)=dR:=by
          rw[zn,if_neg Xe,if_neg h1,if_neg h3,if_neg h4,if_pos h6]
         have s2:A0 (T'.φ (T'.φ x))=aR:=by
          rw[zn,if_neg Xe,if_neg (s1 ▸ Q9.symm),if_neg (s1 ▸ R5),if_pos s1]
         rw[zn,if_neg Xe,if_neg (s2 ▸ uL),if_neg (s2 ▸ pK),
          if_neg (s2 ▸ vP),if_neg (s2 ▸ jZ),s2,bV,h6]
        ·
         have e3 : ∀ y:D',
           A0 y≠T.α dL → A0 y≠aL → A0 y≠bL →
           A0 y≠dR → A0 y≠aR → A0 y≠bR →
           A0 (T'.φ y)=T.φ (A0 y) ∧
           A0 (T'.φ y)≠T.α dL ∧ A0 (T'.φ y)≠aL ∧ A0 (T'.φ y)≠bL ∧
           A0 (T'.φ y)≠dR ∧ A0 (T'.φ y)≠aR ∧ A0 (T'.φ y)≠bR:=by
          intro y n1 n2 n3 n4 n5 n6
          have Xd:A0 (T'.φ y)=T.φ (A0 y):=by
           rw[zn,if_neg Xe,if_neg n1,if_neg n3,if_neg n4,if_neg n6]
          refine⟨Xd,?_,?_,?_,?_,?_,?_⟩
          · rw[Xd];intro h;exact (z5 y).2.2.1 (T.φ.injective (h.trans cQ.symm))
          · rw[Xd];intro h;exact (z5 y).2.2.2.1 (T.φ.injective h)
          · rw[Xd];intro h;exact n2 (T.φ.injective (h.trans aF.symm))
          · rw[Xd];intro h;exact (z5 y).2.1 (T.φ.injective (h.trans g8.symm))
          · rw[Xd];intro h;exact (z5 y).2.2.2.2.2 (T.φ.injective h)
          · rw[Xd];intro h;exact n5 (T.φ.injective (h.trans bV.symm))
         obtain⟨s1,n11,n12,n13,n14,n15,n16⟩:=e3 x h1 h2 h3 h4 h5 h6
         obtain⟨s2,n21,n22,n23,n24,n25,n26⟩:=e3 (T'.φ x) n11 n12 n13 n14 n15 n16
         obtain⟨s3,_,_,_,_,_,_⟩:=e3 (T'.φ (T'.φ x)) n21 n22 n23 n24 n25 n26
         rw[s3,s2,s1];exact T.wA hT (A0 x)
 have Zs : T'.q8:=⟨Xm,P1,Qh⟩
 let M3:D' := B9 (T.α dL) X2
 let Yl : D' := B9 dR N1
 let uv : D' := B9 bL W2
 let xw : D' := B9 aR Y1
 let B6:D → D' := fun x =>
  if hx:x≠d ∧ x≠T.α d ∧ x≠eL ∧ x≠T.α eL ∧ x≠eR ∧ x≠T.α eR
  then B9 x hx
  else if x=d ∨ x=eL ∨ x=T.α eL then M3
  else Yl
 have uK : ∀ x:D',B6 (A0 x)=x:=fun x=>by
  dsimp only[B6];rw[dif_pos (z5 x)]
 have yG : ∀ x:D,T'.face (B6 (T.φ x))=T'.face (B6 x):=by
  intro x
  by_cases hx:x≠d ∧ x≠T.α d ∧ x≠eL ∧ x≠T.α eL ∧ x≠eR ∧ x≠T.α eR
  ·
   let x' : D' := B9 x hx
   have ye:B6 x=x' := by dsimp only[B6];rw[dif_pos hx]
   rw[ye]
   by_cases h1:x=T.α dL
   ·
    have xd:T.φ x=d:=by rw[h1];exact bG
    have yu : x' = M3:=G5 h1
    rw[xd,yu]
    dsimp only[B6];rw[dif_neg (by simp),if_pos (Or.inl rfl)]
   ·
    by_cases h2:x=bL
    ·
     have xd:T.φ x=T.α eL:=by rw[h2];exact U4
     have yu : x' = uv := G5 h2
     rw[xd,yu]
     dsimp only[B6];rw[dif_neg (by simp),if_pos (Or.inr (Or.inr rfl))]
     have zs:T'.φ uv = M3:=G5 (by
      rw[zn];by_cases Xe:m=0
      · rw[if_pos Xe,if_neg U2.symm,if_neg R5.symm,if_pos rfl]
      · rw[if_neg Xe,if_neg U2.symm,if_pos rfl])
     rw[← zs,T'.face_φ]
    ·
     by_cases h3:x=dR
     ·
      have xd:T.φ x=eR:=by rw[h3]
      have yu : x' = Yl := G5 h3
      rw[xd,yu]
      dsimp only[B6];rw[dif_neg (by simp),if_neg (by simp[jS,cZ,bD])]
     ·
      by_cases h4:x=bR
      ·
       have xd:T.φ x=T.α eR:=by rw[h4];exact S9
       rw[xd]
       dsimp only[B6]
       rw[dif_neg (by simp),if_neg (by simp[c9,l1,f9])]
       have Lp:m≠0:=by
        intro Xe
        have P7:aL=T.α eR:=by rw[J7,← R7,Xe]
        have Ek:bR=T.α eL:=T.φ.injective (S9.trans P7.symm)
        exact hx.2.2.2.1 (h4.trans Ek)
       have zs:T'.φ x' = Yl := G5 (by
        rw[zn,if_neg Lp]
        change (if x=T.α dL then aL else if x=bL then T.α dL else if x=dR then aR else if x=bR then dR else T.φ x)=dR
        rw[if_neg h1,if_neg h2,if_neg h3,if_pos h4])
       rw[← zs,T'.face_φ]
      ·
       have tQ:T.φ x≠d ∧ T.φ x≠T.α d ∧ T.φ x≠eL ∧ T.φ x≠T.α eL ∧
         T.φ x≠eR ∧ T.φ x≠T.α eR :=
        ⟨fun h=>h1 (T.φ.injective (h.trans bG.symm)),
        fun h=>hx.2.2.2.2.1 (T.φ.injective (h.trans cJ.symm)),
        fun h=>hx.1 (T.φ.injective (h.trans aQ.symm)),
        fun h=>h2 (T.φ.injective (h.trans U4.symm)),
        fun h=>h3 (T.φ.injective (h.trans eP.symm)),
        fun h=>h4 (T.φ.injective (h.trans S9.symm))⟩
       have zs:T'.φ x' = B9 (T.φ x) tQ:=G5 (by
        rw[zn]
        by_cases Xe:m=0
        ·
         rw[if_pos Xe];change (if x=T.α dL then dR else if x=dR then bL else if x=bL then T.α dL else T.φ x)=T.φ x
         rw[if_neg h1,if_neg h3,if_neg h2]
        ·
         rw[if_neg Xe];change (if x=T.α dL then aL else if x=bL then T.α dL else if x=dR then aR else if x=bR then dR else T.φ x)=T.φ x
         rw[if_neg h1,if_neg h2,if_neg h3,if_neg h4])
       dsimp only[B6];rw[dif_pos tQ,← zs,T'.face_φ]
  ·
   push Not at hx
   by_cases h1:x=d
   · subst h1;dsimp only[B6];rw[aQ,dif_neg (by simp),dif_neg (by simp),if_pos (Or.inl rfl),if_pos (Or.inr (Or.inl rfl))]
   ·
    by_cases h2:x=T.α d
    · subst h2;dsimp only[B6];rw[g8,dif_pos N1,dif_neg (by simp),if_neg (by simp[T.α_ne d,l6.symm,qE.symm])]
    ·
     by_cases h3:x=eL
     · subst h3;dsimp only[B6];rw[cQ,dif_pos X2,dif_neg (by simp),if_pos (Or.inr (Or.inl rfl))]
     ·
      by_cases h4:x=T.α eL
      ·
       subst h4
       have yk:B6 (T.α eL)=M3:=by
        dsimp only[B6];rw[dif_neg (by simp),if_pos (Or.inr (Or.inr rfl))]
       rw[yk]
       by_cases Xe:m=0
       ·
        have P7:T.φ (T.α eL)=T.α eR:=by
         change aL=T.α eR;rw[J7,← R7,Xe]
        have wt:B6 (T.φ (T.α eL))=Yl := by
         rw[P7];dsimp only[B6];rw[dif_neg (by simp),if_neg (by simp[c9,l1,f9])]
        rw[wt]
        have zs:T'.φ M3=Yl := G5 (by
         rw[zn,if_pos Xe];dsimp only[M3,Yl,B9,A0];rw[if_pos rfl])
        rw[← zs,T'.face_φ]
       ·
        have b8:=a9 2 (by omega) (by omega)
        rw[← J7] at b8
        have wt:B6 (T.φ (T.α eL))=B9 aL b8:=by
         dsimp only[B6];rw[dif_pos b8]
        rw[wt]
        have zs:T'.φ M3=B9 aL b8:=G5 (by
         rw[zn,if_neg Xe];dsimp only[M3,B9,A0];rw[if_pos rfl])
        rw[← zs,T'.face_φ]
      ·
       by_cases h5:x=eR
       ·
        subst h5;dsimp only[B6]
        rw[cJ,dif_neg (by simp),dif_neg (by simp),
         if_neg (by simp[T.α_ne d,l6.symm,qE.symm]),
         if_neg (by simp[jS,cZ,bD])]
       ·
        have h6:x=T.α eR:=hx h1 h2 h3 h4 h5
        subst h6
        have yk:B6 (T.α eR)=Yl := by
         dsimp only[B6];rw[dif_neg (by simp),if_neg (by simp[c9,l1,f9])]
        have wt:B6 (T.φ (T.α eR))=xw := by
         dsimp only[B6];rw[dif_pos Y1]
        rw[yk,wt]
        have zs:T'.φ Yl = xw := G5 (by
         rw[zn]
         by_cases Xe:m=0
         ·
          have P7:aL=T.α eR:=by rw[J7,← R7,Xe]
          have c7:aR=bL:=by
           dsimp only[aR,bL];rw[← P7];simp[aL,pow_succ',m9]
          rw[if_pos Xe];simp[Yl,xw,B9,A0,Q9.symm,c7]
         · rw[if_neg Xe];simp[Yl,xw,B9,A0,Q9.symm,R5])
        rw[← zs,T'.face_φ]
 have zG : ∀ x y:D,T.φ.SameCycle x y → T'.face (B6 x)=T'.face (B6 y):=by
  intro x y Wv
  obtain⟨n,hn⟩:=(qb T.φ x y).mp Wv
  rw[← hn]
  clear Wv hn
  induction n with
  | zero=>rfl
  | succ n ih=>rw[pow_succ',m9,yG,ih]
 let qF:T.Face → T'.Face:=fun f =>
  Quotient.liftOn f (fun x=>T'.face (B6 x)) zG
 have M7 : ∀ x:D,qF (T.face x)=T'.face (B6 x):=fun _ => rfl
 have s7:qF (T.face qk)=T'.face zo:=by
  rw[M7,show qk=A0 zo from rfl,uK]
 have a5:qF (T.face d)=T'.face ((T'.σ ^ i) zo):=by
  rw[M7]
  have kh:B6 d=M3:=by dsimp only[B6];rw[dif_neg (by simp),if_pos (Or.inl rfl)]
  rw[kh]
  have hα : M3=T'.α ((T'.σ ^ (i - 1)) zo):=G5 (by
   rw[aD,U0 (i - 1) (by omega),if_pos le_rfl])
  rw[hα,T'.k1]
  congr 1
  have yU:T'.σ ((T'.σ ^ (i - 1)) zo)=(T'.σ ^ ((i - 1)+1)) zo:=by
   rw[pow_succ',m9]
  exact yU.trans (congrArg (fun r=>(T'.σ ^ r) zo) (by omega))
 have a8:qF (T.face dR)=T'.face ((T'.σ ^ (i+m)) zo):=by
  rw[M7]
  have Aq:B6 dR=Yl := by dsimp only[B6];rw[dif_pos N1]
  rw[Aq]
  have lE:Yl = (T'.σ ^ (i+m)) zo:=G5 (by
   rw[U0 (i+m) (by omega),if_neg (by omega),if_neg (by omega)]
   simp[Yl,dR,B9,A0,show i+m+1 - m=i+1 by omega])
  rw[lE]
 have lW : ∀ r,r < i - 1 → qF (T.face (ds (r+1)))=T'.face ((T'.σ ^ (r+1)) zo):=by
  intro r hr
  rw[M7]
  have Wq:B6 (ds (r+1))=(T'.σ ^ (r+1)) zo:=G5 (by
   dsimp only[B6];rw[dif_pos (P4 (r+1) (by omega) (by omega))]
   rw[U0 (r+1) (by omega),if_pos (by omega)])
  rw[Wq]
 have lU : ∀ r,i < r → r < k → qF (T.face (ds (r+1)))=T'.face ((T'.σ ^ (r+m)) zo):=by
  intro r Ys yc
  rw[M7]
  have Wq:B6 (ds (r+1))=(T'.σ ^ (r+m)) zo:=G5 (by
   dsimp only[B6];rw[dif_pos (P4 (r+1) (by omega) (by omega))]
   rw[U0 (r+m) (by omega),if_neg (by omega),if_neg (by omega)]
   simp[B9,A0,show r+m+1 - m=r+1 by omega])
  rw[Wq]
 have gQ:T.face d≠T.face dR:=fun h=>by
  have:=T.zq hT qk (r:=i) (s:=i+1) (by omega) (by omega) h;omega
 have Pp:T.face d≠T.face qk:=fun h=>by
  have:=T.zq hT qk (r:=i) (s:=0) (by omega) (by omega) h;omega
 have Rx:T.face dR≠T.face qk:=fun h=>by
  have:=T.zq hT qk (r:=i+1) (s:=0) (by omega) (by omega) h;omega
 have Po:T.face bL≠T.face d ∧ T.face bL≠T.face dR:=by
  constructor
  ·
   intro h
   rcases T.W0 hT d bL h with h1 | h1 | h1
   · exact W2.1 h1
   · exact W2.2.2.1 h1
   · exact U2 (h1.trans x0).symm
  ·
   intro h
   rcases T.W0 hT dR bL h with h1 | h1 | h1
   · exact R5 h1.symm
   · exact W2.2.2.2.2.1 h1
   · exact W2.2.1 (h1.trans k9)
 have Aw:T.face aR≠T.face d ∧ T.face aR≠T.face dR:=by
  constructor
  ·
   intro h
   rcases T.W0 hT d aR h with h1 | h1 | h1
   · exact Y1.1 h1
   · exact Y1.2.2.1 h1
   ·
    rw[x0] at h1
    have:T.src aR=T.src (T.α dL):=congrArg T.src h1
    rw[T.src_φ,U6] at this;exact k0 this.symm
  ·
   intro h
   rcases T.W0 hT dR aR h with h1 | h1 | h1
   ·
    have:T.src aR=T.src dR:=congrArg T.src h1
    rw[T.src_φ,U6,L7] at this;exact aK this
   · exact Y1.2.2.2.2.1 h1
   · exact Y1.2.1 (h1.trans k9)
 have vF:Function.Surjective
   (fun f:{f:T.Face // f≠T.face d ∧ f≠T.face dR}=>qF f.1):=by
  intro f'
  induction f' using Quotient.ind with
  | _ x' =>
   change ∃ f:{f:T.Face // f≠T.face d ∧ f≠T.face dR},qF f.1=T'.face x'
   by_cases Xi:T.face (A0 x')=T.face d
   ·
    refine⟨⟨T.face bL,Po⟩,?_⟩
    rw[M7,show B6 bL=uv by dsimp only[B6];rw[dif_pos W2]]
    have V3:x' = M3:=G5 (by
     rcases T.W0 hT d (A0 x') Xi with h | h | h
     · exact ((z5 x').1 h).elim
     · exact ((z5 x').2.2.1 h).elim
     · exact h.trans x0)
    rw[V3]
    have zs:T'.φ uv = M3:=G5 (by
     rw[zn];by_cases Xe:m=0
     · rw[if_pos Xe,if_neg U2.symm,if_neg R5.symm,if_pos rfl]
     · rw[if_neg Xe,if_neg U2.symm,if_pos rfl])
    rw[← zs,T'.face_φ]
   ·
    by_cases Yj:T.face (A0 x')=T.face dR
    ·
     refine⟨⟨T.face aR,Aw⟩,?_⟩
     rw[M7,show B6 aR=xw by dsimp only[B6];rw[dif_pos Y1]]
     have V3:x' = Yl := G5 (by
      rcases T.W0 hT dR (A0 x') Yj with h | h | h
      · exact h
      · exact ((z5 x').2.2.2.2.1 h).elim
      · exact ((z5 x').2.1 (h.trans k9)).elim)
     rw[V3]
     have zs:T'.φ Yl = xw := G5 (by
      rw[zn];by_cases Xe:m=0
      ·
       have P7:aL=T.α eR:=by rw[J7,← R7,Xe]
       have c7:aR=bL:=by
        dsimp only[aR,bL];rw[← P7];simp[aL,pow_succ',m9]
       rw[if_pos Xe];simp[Yl,xw,B9,A0,Q9.symm,c7]
      · rw[if_neg Xe];simp[Yl,xw,B9,A0,Q9.symm,R5])
     rw[← zs,T'.face_φ]
    · exact⟨⟨T.face (A0 x'),Xi,Yj⟩,by rw[M7,uK]⟩
 have Qr:Fintype.card {f:T.Face // f≠T.face d ∧ f≠T.face dR}=Fintype.card T'.Face:=by
  have ra : T'.E+3=T.E:=by
   have h1:=T.qZ d
   have h2:=qh.dY zx
   have h3:=qi.dY zu
   dsimp only[qh,qi,T'] at h1 h2 h3 ⊢;omega
  have xo : T'.F+2=T.F:=by
   have ro:T.V+T.F=T.E+2:=hT.1.2
   have rk:T'.V+T'.F=T'.E+2:=Xm.2
   omega
  have Wr:(Finset.univ.filter fun f:T.Face=>f≠T.face d ∧ f≠T.face dR) =
    (Finset.univ.erase (T.face d)).erase (T.face dR):=by
   ext f;simp[and_comm]
  rw[Fintype.card_subtype,Wr,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨gQ.symm,Finset.mem_univ _⟩),
   Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  rw[DartMap.F,qd] at xo
  rw[DartMap.F,qd] at xo
  change Fintype.card T'.Face+2=Fintype.card T.Face at xo
  omega
 have Ap:Function.Bijective (fun f:{f:T.Face // f≠T.face d ∧ f≠T.face dR}=>qF f.1) :=
  (Fintype.bijective_iff_surjective_and_card _).mpr ⟨vF,Qr⟩
 have jC : ∀ R9 T1:T.Face,R9≠T.face d → R9≠T.face dR →
   T1≠T.face d → T1≠T.face dR → qF R9=qF T1 → R9=T1:=fun R9 T1 h1a h1b h2a h2b Wq =>
  congrArg Subtype.val (Ap.1 (a₁ := ⟨R9,h1a,h1b⟩) (a₂ := ⟨T1,h2a,h2b⟩) Wq)
 have hN : ∀ f:T.Face,f≠T.face qk → qF f≠T'.face zo:=by
  intro f hf Wq
  by_cases h1:f=T.face d
  ·
   rw[h1,a5] at Wq
   have:=T'.zq Zs zo (r:=i) (s:=0) (by omega) (by omega) Wq;omega
  ·
   by_cases h2:f=T.face dR
   ·
    rw[h2,a8] at Wq
    have:=T'.zq Zs zo (r:=i+m) (s:=0) (by omega) (by omega) Wq;omega
   · exact hf (jC f (T.face qk) h1 h2 Pp.symm Rx.symm (Wq.trans s7.symm))
 have dX : ∀ a:T.Vert,∀ f:T.Face,T.G2 a f → T'.G2 (p a) (qF f):=by
  rintro a f ⟨x,rfl,rfl⟩
  by_cases hx:x≠d ∧ x≠T.α d ∧ x≠eL ∧ x≠T.α eL ∧ x≠eR ∧ x≠T.α eR
  ·
   refine⟨B9 x hx,(Q8 (B9 x hx)).symm,?_⟩
   rw[M7];dsimp only[B6];rw[dif_pos hx]
  ·
   push Not at hx
   by_cases h1:x=d
   ·
    subst h1
    refine⟨(T'.σ ^ i) zo,?_,a5.symm⟩
    rw[T'.q4,← Q8 zo];exact congrArg p Q2.symm
   ·
    by_cases h2:x=T.α d
    ·
     subst h2
     have K4:T.face (T.α d)=T.face dR:=by rw[← g8,T.face_φ]
     refine⟨(T'.σ ^ (i+m)) zo,?_,by rw[K4,a8]⟩
     rw[T'.q4,← Q8 zo]
     exact (T8 A9 u).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    ·
     by_cases h3:x=eL
     ·
      subst h3
      have K4:T.face eL=T.face d:=T.face_φ d
      refine⟨(T'.σ ^ i) zo,?_,by rw[K4,a5]⟩
      rw[T'.q4,← Q8 zo,R6]
      exact (T8 A9 u).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
     ·
      by_cases h4:x=T.α eL
      ·
       subst h4
       refine⟨M3,?_,?_⟩
       · rw[← Q8 M3];exact congrArg p P2.symm
       · rw[M7];dsimp only[B6];rw[dif_neg (by simp),if_pos (Or.inr (Or.inr rfl))]
      ·
       by_cases h5:x=eR
       ·
        subst h5
        have K4:T.face eR=T.face dR:=T.face_φ dR
        refine⟨T'.φ Yl,?_,?_⟩
        · rw[T'.src_φ,← l0 Yl];exact congrArg p Y6.symm
        ·
         rw[T'.face_φ,K4,M7]
         dsimp only[B6];rw[dif_pos N1]
       ·
        have h6:x=T.α eR:=hx h1 h2 h3 h4 h5
        subst h6
        refine⟨Yl,?_,?_⟩
        ·
         rw[← Q8 Yl,L7,R0]
         exact (T8 A9 u).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
        ·
         rw[M7];dsimp only[B6]
         rw[dif_neg (by simp),if_neg (by simp[c9,l1,f9])]
 have fY : ∀ f:T.Face,T.G2 u f →
   f≠T.face qk ∧ ∃ r,i - 1 ≤ r ∧ r ≤ i - 1+m ∧ qF f=T'.face ((T'.σ ^ (r+1)) zo):=by
  intro f hfu
  obtain⟨t,htlt,rfl⟩:=(T.wY (T.α d) f).mp hfu
  have Ui:t ≤ m+2:=by change t < T.qs u at htlt;omega
  have k5 : ∃ r,i - 1 ≤ r ∧ r ≤ i - 1+m ∧
    qF (T.face (ys t))=T'.face ((T'.σ ^ (r+1)) zo):=by
   by_cases ht0:t=0
   ·
    subst ht0
    have K4:T.face (T.α d)=T.face dR:=by rw[← g8,T.face_φ]
    exact⟨i - 1+m,by omega,le_rfl,by rw[jF,K4,a8,show i - 1+m+1=i+m by omega]⟩
   ·
    by_cases ht1:t=1
    ·
     subst ht1
     have K4:T.face eL=T.face d:=T.face_φ d
     exact⟨i - 1,le_rfl,by omega,by rw[g2,K4,a5,show i - 1+1=i by omega]⟩
    ·
     by_cases Bw:t=m+2
     ·
      subst Bw
      refine⟨i - 1+m,by omega,le_rfl,?_⟩
      rw[R7,M7]
      have Ad:B6 (T.α eR)=Yl := by
       dsimp only[B6];rw[dif_neg (by simp),if_neg (by simp[c9,l1,f9])]
      have lE:Yl = (T'.σ ^ (i+m)) zo:=G5 (by
       rw[U0 (i+m) (by omega),if_neg (by omega),if_neg (by omega)]
       simp[Yl,dR,B9,A0,show i+m+1 - m=i+1 by omega])
      rw[Ad,lE,show i - 1+m+1=i+m by omega]
     ·
      refine⟨i+t - 3,by omega,by omega,?_⟩
      rw[M7]
      have Wq:B6 (ys t)=(T'.σ ^ (i+t - 2)) zo:=G5 (by
       dsimp only[B6];rw[dif_pos (a9 t (by omega) (by omega))]
       rw[U0 (i+t - 2) (by omega),if_neg (by omega),if_pos (by omega)]
       simp[B9,A0,show i+t - 2 - i+2=t by omega])
      rw[Wq,show i+t - 3+1=i+t - 2 by omega]
  obtain⟨r,Ys,yc,hrq⟩:=k5
  refine⟨?_,r,Ys,yc,hrq⟩
  intro Wq
  rw[Wq,s7] at hrq
  have:=T'.zq Zs zo (r:=0) (s:=r+1) (by omega) (by omega) hrq
  omega
 refine⟨i,m,D',inferInstance,T',zo,hi1,hik,Zs,kn,?_,
  p,qF,?_,?_,T8,?_,?_,s7,hN,a5,a8,
  lW,lU,jC,?_,dX,fY⟩
 · omega
 · exact Q8 zo
 · rw[← Q8 zo];exact (T8 u A9).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
 ·
  intro r hr
  rw[← l0 ((T'.σ ^ r) zo),U0 r (by omega),if_pos hr]
 ·
  intro r Ys yc
  rw[← l0 ((T'.σ ^ r) zo),U0 r (by omega),if_neg (by omega),if_neg (by omega)]
 ·
  intro f' ml
  obtain⟨⟨f,hf1,hf2⟩,rfl⟩:=vF f'
  exact⟨f,fun h=>ml (h ▸ s7),hf1,hf2,rfl⟩
end TriangulationContraction
end
end DartMap
namespace StraightLine
noncomputable section
open scoped Classical
open PermCycles DartMap
abbrev D9 {D:Type} (T:DartMap D) (qk:D):Type :=
 {f:T.Face // f≠T.face qk}
def A3 {D:Type} [Fintype D] {T:DartMap D} {qk:D}
  (Xa:T.Vert → D9 T qk → Fin 3) (z:T.Vert) (c:Fin 3):Finset (D9 T qk) :=
 Finset.univ.filter fun F=>Xa z F=c
lemma qo {D:Type} [Fintype D] {T:DartMap D} {qk:D}
  (Xa:T.Vert → D9 T qk → Fin 3) (z:T.Vert) (c:Fin 3) (F:D9 T qk) :
  F ∈ A3 Xa z c ↔ Xa z F=c:=by
 simp[A3]
set_option maxHeartbeats 800000 in
theorem zE {D:Type} [Fintype D] (T:DartMap D)
  (hT:T.q8) (Ym:3 ≤ T.V) (qk:D) :
  ∃ Xa:T.Vert → D9 T qk → Fin 3,
   (∀ F:D9 T qk,
    Xa (T.src qk) F=0 ∧
    Xa (T.dst qk) F=1 ∧
    Xa (T.dst ((T.σ ^ (T.qs (T.src qk) - 1)) qk)) F=2) ∧
   (∀ r,r ≤ T.qs (T.src qk) - 1 →
    ∀ j (hj:j < T.qs (T.src qk) - 1),
     let Gj:D9 T qk:=⟨T.face ((T.σ ^ (j+1)) qk),fun Wq=>by
      have:=T.zq hT qk (r:=j+1) (s:=0) (by omega) (by omega) Wq;omega⟩
     (j < r → Xa (T.dst ((T.σ ^ r) qk)) Gj=2) ∧
     (r ≤ j → Xa (T.dst ((T.σ ^ r) qk)) Gj=1)) ∧
   (∀ z:T.Vert,z≠T.src qk →
    (∀ j (hj:j < T.qs (T.src qk) - 1),
     let Gj:D9 T qk:=⟨T.face ((T.σ ^ (j+1)) qk),fun Wq=>by
      have:=T.zq hT qk (r:=j+1) (s:=0) (by omega) (by omega) Wq;omega⟩
     Xa z Gj≠0) ∧
    (∀ r s (hr:r < T.qs (T.src qk) - 1) (hs:s < T.qs (T.src qk) - 1),
     let Gr:D9 T qk:=⟨T.face ((T.σ ^ (r+1)) qk),fun Wq=>by
      have:=T.zq hT qk (r:=r+1) (s:=0) (by omega) (by omega) Wq;omega⟩
     let Gs:D9 T qk:=⟨T.face ((T.σ ^ (s+1)) qk),fun Wq=>by
      have:=T.zq hT qk (r:=s+1) (s:=0) (by omega) (by omega) Wq;omega⟩
     r ≤ s → Xa z Gr=1 → Xa z Gs=1)) ∧
   (∀ (F:D9 T qk) (a z:T.Vert),
    T.G2 a F.1 → z≠a → A3 Xa a (Xa z F) ⊂ A3 Xa z (Xa z F)):=by
 generalize hn:T.V=n
 induction n using Nat.strong_induction_on generalizing D with
 | h n ih =>
  let A9:=T.src qk
  let xh:=T.qs (T.src qk)
  have S2:2 ≤ xh:=T.aG hT (T.src qk)
  let k:=xh - 1
  let w : ℕ → T.Vert:=fun r=>T.dst ((T.σ ^ r) qk)
  have zy : ∀ r,w r≠A9:=fun r h =>
   hT.2.1.1 ((T.σ ^ r) qk) ((T.q4 r qk).trans h.symm)
  have Nk : ∀ j,j < k → T.face ((T.σ ^ (j+1)) qk)≠T.face qk:=fun j hj Wq=>by
   have:=T.zq hT qk (r:=j+1) (s:=0) (by omega) (by omega) Wq;omega
  let G : ∀ j,j < k → D9 T qk:=fun j hj=>⟨T.face ((T.σ ^ (j+1)) qk),Nk j hj⟩
  by_cases Zp:4 ≤ T.V
  ·
   obtain⟨i,m,D',xo,T',zo,hi1,hik,Zs,kn,hk',p,qF,
    cN,hp_u,T8,jW,mE,s7,hN,
    a5,a8,lW,lU,jC,Dl,dX,fY⟩ :=
    T.Jt hT Zp qk
   obtain⟨reg',eD,G8,K2,Q0⟩ :=
    ih T'.V (by omega) T' Zs (by omega) zo rfl
   let mP:=T'.src zo
   let ud := T'.qs (T'.src zo)
   have Va:2 ≤ ud := T'.aG Zs (T'.src zo)
   let k' := ud - 1
   have Uq:k' = k - 1+m:=hk'
   let w' : ℕ → T'.Vert:=fun r=>T'.dst ((T'.σ ^ r) zo)
   have Cy : ∀ j,j < k' → T'.face ((T'.σ ^ (j+1)) zo)≠T'.face zo:=fun j hj Wq=>by
    have:=T'.zq Zs zo (r:=j+1) (s:=0) (by omega) (by omega) Wq;omega
   let G' : ∀ j,j < k' → D9 T' zo:=fun j hj=>⟨T'.face ((T'.σ ^ (j+1)) zo),Cy j hj⟩
   let Xy:D9 T qk → D9 T' zo:=fun F=>⟨qF F.1,hN F.1 F.2⟩
   let u:=w i
   let FL:D9 T qk:=G (i - 1) (by omega)
   let FR:D9 T qk:=G i (by omega)
   have dW:FL.1=T.face ((T.σ ^ i) qk):=by
    change T.face ((T.σ ^ (i - 1+1)) qk) = _;rw[show i - 1+1=i by omega]
   have cL:FR.1=T.face ((T.σ ^ (i+1)) qk):=rfl
   have gQ:FL≠FR:=fun h=>by
    have h1:T.face ((T.σ ^ i) qk)=T.face ((T.σ ^ (i+1)) qk) :=
     dW.symm.trans ((congrArg Subtype.val h).trans cL)
    have:=T.zq hT qk (r:=i) (s:=i+1) (by omega) (by omega) h1;omega
   have s4:Xy FL=G' (i - 1) (by omega):=Subtype.ext (by
    change qF FL.1=T'.face ((T'.σ ^ (i - 1+1)) zo)
    rw[dW,a5,show i - 1+1=i by omega])
   have p1:Xy FR=G' (i - 1+m) (by omega):=Subtype.ext (by
    change qF FR.1=T'.face ((T'.σ ^ (i - 1+m+1)) zo)
    rw[cL,a8,show i - 1+m+1=i+m by omega])
   have b2 : ∀ j (hj:j < k),
     Xy (G j hj)=if Xh:j ≤ i - 1 then G' j (by omega) else G' (j - 1+m) (by omega):=by
    intro j hj
    by_cases h1:j < i - 1
    · rw[dif_pos (by omega)];exact Subtype.ext (lW j h1)
    ·
     by_cases h2:j=i - 1
     ·
      rw[dif_pos (by omega)]
      apply Subtype.ext
      change qF (T.face ((T.σ ^ (j+1)) qk))=T'.face ((T'.σ ^ (j+1)) zo)
      rw[show j+1=i by omega,a5]
     ·
      by_cases h3:j=i
      ·
       rw[dif_neg (by omega)]
       apply Subtype.ext
       change qF (T.face ((T.σ ^ (j+1)) qk))=T'.face ((T'.σ ^ (j - 1+m+1)) zo)
       rw[h3,a8,show i - 1+m+1=i+m by omega]
      ·
       rw[dif_neg (by omega)]
       apply Subtype.ext
       change qF (T.face ((T.σ ^ (j+1)) qk))=T'.face ((T'.σ ^ (j - 1+m+1)) zo)
       rw[lU j (by omega) hj,show j - 1+m+1=j+m by omega]
   let Xt := w' (i - 1)
   let Xs := w' (i+m)
   have cA:Xt = p (w (i - 1)):=jW (i - 1) le_rfl
   have cH:Xs = p (w (i+1)):=by
    have h:=mE (i+m) le_rfl (by omega)
    simpa[Xs,w',w,show i+m+1 - m=i+1 by omega] using h
   have j9 : ∀ a b:T.Vert,a≠u → b≠u → p a=p b → a=b:=by
    intro a b ha hb h
    rcases (T8 a b).mp h with h1 | ⟨_,h2⟩ | ⟨h1,_⟩
    · exact h1
    · exact (hb h2).elim
    · exact (ha h1).elim
   have Q6:w (i - 1)≠u:=fun h=>by
    have:=T.z6 hT qk (r:=i - 1) (s:=i) (by omega) (by omega) h;omega
   have T9:w (i+1)≠u:=fun h=>by
    have:=T.z6 hT qk (r:=i+1) (s:=i) (by omega) (by omega) h;omega
   have xZ:Xt ≠ Xs := fun h=>by
    have:=T'.z6 Zs zo (r:=i - 1) (s:=i+m) (by omega) (by omega) h;omega
   have F1 : ∀ F' : D9 T' zo,¬ (reg' Xs F' = 1 ∧ reg' Xt F' = 2):=by
    intro F' ⟨h1,h2⟩
    by_cases hi1' : i - 1=0
    ·
     have jo:Xt = T'.dst zo:=by simp[Xt,w',hi1']
     rw[jo,(eD F').2.1] at h2;cases h2
    ·
     have Yc:T'.G2 Xt (G' (i - 2) (by omega)).1 :=
      (T'.zm Zs zo (i - 2) Xt).mpr
       (Or.inr (Or.inr (by simp[Xt,w',show i - 2+1=i - 1 by omega])))
     have Qz:reg' Xs (G' (i - 2) (by omega))=2 :=
      (G8 (i+m) (by omega) (i - 2) (by omega)).1 (by omega)
     have Wr:=Q0 (G' (i - 2) (by omega)) Xt Xs Yc xZ.symm
     rw[Qz] at Wr
     have Xk:F' ∈ A3 reg' Xs 2:=Wr.1 ((qo reg' Xt 2 F').mpr h2)
     rw[qo] at Xk
     rw[Xk] at h1;cases h1
   let Xa:T.Vert → D9 T qk → Fin 3:=fun z F =>
    if z=u then
     if F=FL then 2
     else if F=FR then 1
     else if reg' Xs (Xy F)=1 then 1
     else if reg' Xt (Xy F)=2 then 2
     else 0
    else reg' (p z) (Xy F)
   have F5 : ∀ z:T.Vert,z≠u → ∀ F:D9 T qk,Xa z F=reg' (p z) (Xy F) :=
    fun z hz F=>by simp[Xa,hz]
   have l4:Xa u FL=2:=by simp[Xa]
   have u9:Xa u FR=1:=by simp[Xa,gQ.symm]
   have S4 : ∀ F:D9 T qk,F≠FL → F≠FR →
     Xa u F=if reg' Xs (Xy F)=1 then 1 else if reg' Xt (Xy F)=2 then 2 else 0 :=
    fun F h1 h2=>by simp[Xa,h1,h2]
   have aA : ∀ F' : D9 T' zo,
     ∃ F:D9 T qk,F≠FL ∧ F≠FR ∧ Xy F=F' := by
    intro F'
    obtain⟨f,hfo,hfL,hfR,hfq⟩:=Dl F'.1 F'.2
    exact⟨⟨f,hfo⟩,fun h=>hfL ((congrArg Subtype.val h).trans dW),
     fun h=>hfR ((congrArg Subtype.val h).trans cL),Subtype.ext hfq⟩
   have jR : ∀ a b:T.Vert,a≠u → b≠u → ∀ c:Fin 3,
     A3 reg' (p a) c ⊂ A3 reg' (p b) c → A3 Xa a c ⊂ A3 Xa b c:=by
    intro a b ha hb c Wr
    rw[Finset.ssubset_iff_of_subset]
    ·
     obtain⟨F',hF'b,hF'a⟩:=Finset.exists_of_ssubset Wr
     obtain⟨F,_,_,ux⟩:=aA F'
     refine⟨F,?_,?_⟩
     · rw[qo,F5 b hb,ux];exact (qo _ _ _ _).mp hF'b
     · rw[qo,F5 a ha,ux];exact mt (qo _ _ _ _).mpr hF'a
    ·
     intro F hF
     rw[qo,F5 b hb]
     rw[qo,F5 a ha] at hF
     exact (qo _ _ _ _).mp (Wr.1 ((qo _ _ _ _).mpr hF))
   have mu:A3 Xa (w (i+1)) 1 ⊂ A3 Xa u 1:=by
    rw[Finset.ssubset_iff_of_subset]
    ·
     refine⟨FR,(qo _ _ _ _).mpr u9,?_⟩
     rw[qo,F5 _ T9,← cH,p1]
     have h2:=(G8 (i+m) (by omega) (i - 1+m) (by omega)).1 (by omega)
     rw[h2];decide
    ·
     intro F hF
     rw[qo,F5 _ T9,← cH] at hF
     rw[qo]
     have Yx:F≠FL:=by
      rintro rfl;rw[s4] at hF
      have h2:=(G8 (i+m) (by omega) (i - 1) (by omega)).1 (by omega)
      rw[h2] at hF;cases hF
     have Zt:F≠FR:=by
      rintro rfl;rw[p1] at hF
      have h2:=(G8 (i+m) (by omega) (i - 1+m) (by omega)).1 (by omega)
      rw[h2] at hF;cases hF
     rw[S4 F Yx Zt,if_pos hF]
   have jw:A3 Xa (w (i - 1)) 2 ⊂ A3 Xa u 2:=by
    rw[Finset.ssubset_iff_of_subset]
    ·
     refine⟨FL,(qo _ _ _ _).mpr l4,?_⟩
     rw[qo,F5 _ Q6,← cA,s4]
     have h1:=(G8 (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
     rw[h1];decide
    ·
     intro F hF
     rw[qo,F5 _ Q6,← cA] at hF
     rw[qo]
     have Yx:F≠FL:=by
      rintro rfl;rw[s4] at hF
      have h1:=(G8 (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
      rw[h1] at hF;cases hF
     have Zt:F≠FR:=by
      rintro rfl;rw[p1] at hF
      have h1:=(G8 (i - 1) (by omega) (i - 1+m) (by omega)).2 (by omega)
      rw[h1] at hF;cases hF
     have Wt:reg' Xs (Xy F)≠1:=fun h1=>F1 (Xy F) ⟨h1,hF⟩
     rw[S4 F Yx Zt,if_neg Wt,if_pos hF]
   have Y8 : ∀ F:D9 T qk,
     Xa A9 F=0 ∧ Xa (w 0) F=1 ∧ Xa (w k) F=2:=by
    intro F
    have Mq:A9≠u:=(zy i).symm
    have Nn:w 0≠u:=fun h=>by
     have:=T.z6 hT qk (r:=0) (s:=i) (by omega) (by omega) h;omega
    have yP:w k≠u:=fun h=>by
     have:=T.z6 hT qk (r:=k) (s:=i) (by omega) (by omega) h;omega
    have Sw:p (w 0)=T'.dst zo:=(jW 0 (by omega)).symm
    have Tx:p (w k)=w' k' := by
     have h:=mE k' (by omega) (by omega)
     simpa[w',w,show k' + 1 - m=k by omega] using h.symm
    rw[F5 _ Mq,F5 _ Nn,F5 _ yP,cN,Sw,Tx]
    exact eD (Xy F)
   have t5 : ∀ r,r ≤ k → ∀ j (hj:j < k),
     (j < r → Xa (w r) (G j hj)=2) ∧ (r ≤ j → Xa (w r) (G j hj)=1):=by
    intro r Xo j hjk
    by_cases xx:r=i
    ·
     rw[xx]
     constructor
     ·
      intro hjr
      by_cases hjL:j=i - 1
      · subst hjL;exact l4
      ·
       have Yx:G j hjk≠FL:=fun h=>hjL (by
        have h1:=congrArg Subtype.val h
        have:=T.zq hT qk (r:=j+1) (s:=i - 1+1) (by omega) (by omega) h1
        omega)
       have Zt:G j hjk≠FR:=fun h=>by
        have h1:=congrArg Subtype.val h
        have:=T.zq hT qk (r:=j+1) (s:=i+1) (by omega) (by omega) h1
        omega
       rw[S4 _ Yx Zt,b2 j hjk,dif_pos (by omega)]
       have jv:reg' Xs (G' j (by omega))=2 :=
        (G8 (i+m) (by omega) j (by omega)).1 (by omega)
       have yi:reg' Xt (G' j (by omega))=2 :=
        (G8 (i - 1) (by omega) j (by omega)).1 (by omega)
       rw[jv,if_neg (by decide),if_pos yi]
     ·
      intro hrj
      by_cases hjR:j=i
      · subst hjR;exact u9
      ·
       have Yx:G j hjk≠FL:=fun h=>by
        have h1:=congrArg Subtype.val h
        have:=T.zq hT qk (r:=j+1) (s:=i - 1+1) (by omega) (by omega) h1
        omega
       have Zt:G j hjk≠FR:=fun h=>hjR (by
        have h1:=congrArg Subtype.val h
        have:=T.zq hT qk (r:=j+1) (s:=i+1) (by omega) (by omega) h1
        omega)
       rw[S4 _ Yx Zt,b2 j hjk,dif_neg (by omega)]
       have yl:reg' Xs (G' (j - 1+m) (by omega))=1 :=
        (G8 (i+m) (by omega) (j - 1+m) (by omega)).2 (by omega)
       rw[if_pos yl]
    ·
     have Eu:w r≠u:=fun h=>xx (T.z6 hT qk (by omega) (by omega) h)
     rw[F5 _ Eu,b2 j hjk]
     by_cases Xh:r < i
     ·
      have yj:p (w r)=w' r:=(jW r (by omega)).symm
      rw[yj]
      split_ifs with hj1
      · exact G8 r (by omega) j (by omega)
      ·
       constructor
       · intro hjr;omega
       · intro _;exact (G8 r (by omega) (j - 1+m) (by omega)).2 (by omega)
     ·
      have yj:p (w r)=w' (r - 1+m):=by
       have h:=mE (r - 1+m) (by omega) (by omega)
       simpa[w',w,show r - 1+m+1 - m=r by omega] using h.symm
      rw[yj]
      split_ifs with hj1
      ·
       constructor
       · intro _;exact (G8 (r - 1+m) (by omega) j (by omega)).1 (by omega)
       · intro hrj;omega
      ·
       constructor
       · intro hjr;exact (G8 (r - 1+m) (by omega) (j - 1+m) (by omega)).1 (by omega)
       · intro hrj;exact (G8 (r - 1+m) (by omega) (j - 1+m) (by omega)).2 (by omega)
   have zZ : ∀ z:T.Vert,z≠A9 →
     (∀ j (hj:j < k),Xa z (G j hj)≠0) ∧
     (∀ r s (hr:r < k) (hs:s < k),r ≤ s → Xa z (G r hr)=1 → Xa z (G s hs)=1):=by
    intro z hzv0
    by_cases Zn:z=u
    ·
     subst Zn
     constructor
     ·
      intro j hj
      by_cases hji:j < i
      · rw[(t5 i (by omega) j hj).1 hji];decide
      · rw[(t5 i (by omega) j hj).2 (by omega)];decide
     ·
      intro r s hr hs hrs h1
      have xx:i ≤ r:=by
       by_contra Xh
       rw[(t5 i (by omega) r hr).1 (by omega)] at h1;cases h1
      exact (t5 i (by omega) s hs).2 (by omega)
    ·
     have U1:p z≠mP:=fun h=>hzv0 (j9 z A9 Zn (zy i).symm (h.trans cN.symm))
     constructor
     ·
      intro j hj
      rw[F5 z Zn,b2 j hj]
      split_ifs with hj1
      · exact (K2 (p z) U1).1 j (by omega)
      · exact (K2 (p z) U1).1 (j - 1+m) (by omega)
     ·
      intro r s hr hs hrs h1
      rw[F5 z Zn,b2 s hs]
      rw[F5 z Zn,b2 r hr] at h1
      by_cases hrc:r ≤ i - 1
      ·
       rw[dif_pos hrc] at h1
       by_cases Yo:s ≤ i - 1
       ·
        rw[dif_pos Yo]
        exact (K2 (p z) U1).2 r s (by omega) (by omega) hrs h1
       ·
        rw[dif_neg Yo]
        exact (K2 (p z) U1).2 r (s - 1+m) (by omega) (by omega) (by omega) h1
      ·
       rw[dif_neg hrc] at h1
       rw[dif_neg (by omega)]
       exact (K2 (p z) U1).2 (r - 1+m) (s - 1+m) (by omega) (by omega) (by omega) h1
   have h8 : ∀ (F:D9 T qk) (a z:T.Vert),
     T.G2 a F.1 → z≠a → A3 Xa a (Xa z F) ⊂ A3 Xa z (Xa z F):=by
    intro F a z Yc hza
    by_cases ha_u:a=u
    ·
     subst ha_u
     have Zn:z≠u:=hza
     by_cases hzv0:z=A9
     ·
      subst hzv0
      rw[(Y8 F).1]
      rw[Finset.ssubset_iff_of_subset]
      ·
       refine⟨FL,(qo _ _ _ _).mpr (Y8 FL).1,?_⟩
       rw[qo,l4];decide
      · intro K _;exact (qo _ _ _ _).mpr (Y8 K).1
     ·
      have U1:p z≠mP:=fun h=>hzv0 (j9 z A9 Zn (zy i).symm (h.trans cN.symm))
      obtain⟨_,r,Ys,yc,hrq⟩:=fY F.1 Yc
      have Nr:Xy F=G' r (by omega):=Subtype.ext hrq
      have gM:Xa z F=reg' (p z) (G' r (by omega)):=by rw[F5 z Zn,Nr]
      have Yt:Xa z F≠0:=by
       rw[gM];exact (K2 (p z) U1).1 r (by omega)
      have Xq:Xa z F=1 ∨ Xa z F=2:=by
       generalize hc:Xa z F=c at Yt ⊢
       fin_cases c
       · exact (Yt rfl).elim
       · exact Or.inl rfl
       · exact Or.inr rfl
      rcases Xq with uc | xc
      ·
       rw[uc]
       have y1:reg' (p z) (G' (i - 1+m) (by omega))=1 :=
        (K2 (p z) U1).2 r (i - 1+m) (by omega) (by omega) yc (gM.symm.trans uc)
       have jN:T'.G2 Xs (G' (i - 1+m) (by omega)).1 :=
        (T'.zm Zs zo (i - 1+m) Xs).mpr
         (Or.inr (Or.inr (by simp[Xs,w',show i - 1+m+1=i+m by omega])))
       have Ns:p z≠Xs := by
        intro h;rw[h] at y1
        have h2:=(G8 (i+m) (by omega) (i - 1+m) (by omega)).1 (by omega)
        rw[h2] at y1;cases y1
       have G3:=Q0 (G' (i - 1+m) (by omega)) Xs (p z) jN Ns
       rw[y1] at G3
       rw[Finset.ssubset_iff_of_subset]
       ·
        obtain⟨K',hK'z,hK'R⟩:=Finset.exists_of_ssubset G3
        obtain⟨K,hKneL,hKneR,hKq⟩:=aA K'
        refine⟨K,?_,?_⟩
        · rw[qo,F5 z Zn,hKq];exact (qo _ _ _ _).mp hK'z
        ·
         rw[qo,S4 K hKneL hKneR]
         have Wt:reg' Xs (Xy K)≠1:=by
          rw[hKq];exact mt (qo _ _ _ _).mpr hK'R
         rw[if_neg Wt]
         split_ifs <;> decide
       ·
        intro K hK
        rw[qo] at hK ⊢
        rw[F5 z Zn]
        by_cases wm:K=FL
        · subst wm;rw[l4] at hK;cases hK
        ·
         by_cases wl:K=FR
         · subst wl;rw[p1];exact y1
         ·
          rw[S4 K wm wl] at hK
          have yl:reg' Xs (Xy K)=1:=by
           by_contra Wt
           rw[if_neg Wt] at hK
           split_ifs at hK <;> cases hK
          exact (qo _ _ _ _).mp (G3.1 ((qo _ _ _ _).mpr yl))
      ·
       rw[xc]
       have y0:reg' (p z) (G' (i - 1) (by omega))=2:=by
        have Nq:reg' (p z) (G' (i - 1) (by omega))≠0 :=
         (K2 (p z) U1).1 (i - 1) (by omega)
        have Jf:reg' (p z) (G' (i - 1) (by omega))≠1:=fun h1=>by
         have:=(K2 (p z) U1).2 (i - 1) r (by omega) (by omega) Ys h1
         rw[← gM,xc] at this;cases this
        have Xj : ∀ c:Fin 3,c≠0 → c≠1 → c=2:=by decide
        exact Xj _ Nq Jf
       have gX:T'.G2 Xt (G' (i - 1) (by omega)).1 :=
        (T'.zm Zs zo (i - 1) Xt).mpr (Or.inr (Or.inl rfl))
       have Hf:p z≠Xt := by
        intro h;rw[h] at y0
        have h1:=(G8 (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
        rw[h1] at y0;cases y0
       have G3:=Q0 (G' (i - 1) (by omega)) Xt (p z) gX Hf
       rw[y0] at G3
       rw[Finset.ssubset_iff_of_subset]
       ·
        obtain⟨K',hK'z,hK'L⟩:=Finset.exists_of_ssubset G3
        obtain⟨K,hKneL,hKneR,hKq⟩:=aA K'
        refine⟨K,?_,?_⟩
        · rw[qo,F5 z Zn,hKq];exact (qo _ _ _ _).mp hK'z
        ·
         rw[qo,S4 K hKneL hKneR]
         have Ww:reg' Xt (Xy K)≠2:=by
          rw[hKq];exact mt (qo _ _ _ _).mpr hK'L
         rw[if_neg Ww]
         split_ifs <;> decide
       ·
        intro K hK
        rw[qo] at hK ⊢
        rw[F5 z Zn]
        by_cases wm:K=FL
        · subst wm;rw[s4];exact y0
        ·
         by_cases wl:K=FR
         · subst wl;rw[u9] at hK;cases hK
         ·
          rw[S4 K wm wl] at hK
          have yi:reg' Xt (Xy K)=2:=by
           by_cases h1:reg' Xs (Xy K)=1
           · rw[if_pos h1] at hK;cases hK
           ·
            rw[if_neg h1] at hK
            by_cases h2:reg' Xt (Xy K)=2
            · exact h2
            · rw[if_neg h2] at hK;cases hK
          exact (qo _ _ _ _).mp (G3.1 ((qo _ _ _ _).mpr yi))
    ·
     by_cases hz_u:z=u
     ·
      subst hz_u
      have yg:a≠u:=Ne.symm hza
      have j7:T'.G2 (p a) (Xy F).1:=dX a F.1 Yc
      by_cases hFL:F=FL
      ·
       subst hFL
       rw[l4]
       have gU:a=A9 ∨ a=w (i - 1):=by
        have h1:=(T.zm hT qk (i - 1) a).mp Yc
        rcases h1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso;apply yg;simpa[u,w,show i - 1+1=i by omega] using h
       rcases gU with rfl | rfl
       ·
        rw[Finset.ssubset_iff_of_subset]
        · exact⟨FL,(qo _ _ _ _).mpr l4,by rw[qo,(Y8 FL).1];decide⟩
        · intro K hK;rw[qo,(Y8 K).1] at hK;cases hK
       · exact jw
      ·
       by_cases hFR:F=FR
       ·
        subst hFR
        rw[u9]
        have gU:a=A9 ∨ a=w (i+1):=by
         have h1:=(T.zm hT qk i a).mp Yc
         rcases h1 with h | h | h
         · exact Or.inl h
         · exact (yg h).elim
         · exact Or.inr h
        rcases gU with rfl | rfl
        ·
         rw[Finset.ssubset_iff_of_subset]
         · exact⟨FR,(qo _ _ _ _).mpr u9,by rw[qo,(Y8 FR).1];decide⟩
         · intro K hK;rw[qo,(Y8 K).1] at hK;cases hK
        · exact mu
       ·
        rw[S4 F hFL hFR]
        by_cases yl:reg' Xs (Xy F)=1
        ·
         rw[if_pos yl]
         by_cases hpa:p a=Xs
         ·
          have w9:a=w (i+1):=j9 a (w (i+1)) yg T9 (hpa.trans cH)
          rw[w9];exact mu
         ·
          have G3:=Q0 (Xy F) (p a) Xs j7 (Ne.symm hpa)
          rw[yl] at G3
          have zD:A3 Xa a 1 ⊂ A3 Xa (w (i+1)) 1 :=
           jR a (w (i+1)) yg T9 1 (by rw[← cH];exact G3)
          exact zD.trans mu
        ·
         rw[if_neg yl]
         by_cases yi:reg' Xt (Xy F)=2
         ·
          rw[if_pos yi]
          by_cases hpa:p a=Xt
          ·
           have w9:a=w (i - 1):=j9 a (w (i - 1)) yg Q6 (hpa.trans cA)
           rw[w9];exact jw
          ·
           have G3:=Q0 (Xy F) (p a) Xt j7 (Ne.symm hpa)
           rw[yi] at G3
           have b4:A3 Xa a 2 ⊂ A3 Xa (w (i - 1)) 2 :=
            jR a (w (i - 1)) yg Q6 2 (by rw[← cA];exact G3)
           exact b4.trans jw
         ·
          rw[if_neg yi]
          have Tr:a≠A9:=by
           rintro rfl
           obtain⟨r,hrdeg,hfr⟩:=(T.wY qk F.1).mp Yc
           have vz:r≠0:=fun h=>F.2 (hfr.trans (by simp[h]))
           have xx:r≠i:=fun h=>hFL (Subtype.ext (hfr.trans (by rw[h,dW])))
           have pz:r≠i+1:=fun h=>hFR (Subtype.ext (hfr.trans (by rw[h,cL])))
           have ux:F=G (r - 1) (by omega):=Subtype.ext (by
            rw[hfr];change _ = T.face ((T.σ ^ (r - 1+1)) qk);rw[show r - 1+1=r by omega])
           rw[ux,b2 (r - 1) (by omega)] at yl yi
           by_cases Xh:r - 1 ≤ i - 1
           ·
            rw[dif_pos Xh] at yi
            exact yi ((G8 (i - 1) (by omega) (r - 1) (by omega)).1 (by omega))
           ·
            rw[dif_neg Xh] at yl
            exact yl ((G8 (i+m) (by omega) (r - 1 - 1+m) (by omega)).2 (by omega))
          have Z7:p a≠mP :=
           fun h=>Tr (j9 a A9 yg (zy i).symm (h.trans cN.symm))
          have yN : ∀ K' : D9 T' zo,reg' (p a) K' = 0 → reg' Xs K' ≠ 1:=by
           intro K' hK'0
           by_cases hpa:p a=Xs
           · rw[← hpa,hK'0];decide
           ·
            have G3:=Q0 (Xy F) (p a) Xs j7 (Ne.symm hpa)
            generalize uc:reg' Xs (Xy F)=c1 at yl G3
            fin_cases c1
            ·
             have Xk:K' ∈ A3 reg' Xs 0:=G3.1 ((qo _ _ _ _).mpr hK'0)
             rw[(qo _ _ _ _).mp Xk];decide
            · exact (yl rfl).elim
            ·
             by_cases htop:i+m=k'
             ·
              have Zq:Xs = w' k' := by simp[Xs,htop]
              rw[Zq,(eD K').2.2];decide
             ·
              have Dr:reg' (p a) (G' (i - 1+m) (by omega))=1:=by
               have Yt:reg' (p a) (G' (i - 1+m) (by omega))≠0 :=
                (K2 (p a) Z7).1 (i - 1+m) (by omega)
               have Ww:reg' (p a) (G' (i - 1+m) (by omega))≠2:=fun h2=>by
                have jN:T'.G2 Xs (G' (i - 1+m) (by omega)).1 :=
                 (T'.zm Zs zo (i - 1+m) Xs).mpr
                  (Or.inr (Or.inr (by simp[Xs,w',show i - 1+m+1=i+m by omega])))
                have yy:=Q0 (G' (i - 1+m) (by omega)) Xs (p a) jN hpa
                rw[h2] at yy
                exact (G3.trans yy).ne rfl
               have Xj : ∀ c:Fin 3,c≠0 → c≠2 → c=1:=by decide
               exact Xj _ Yt Ww
              have Kx:reg' (p a) (G' (i+m) (by omega))=1 :=
               (K2 (p a) Z7).2 (i - 1+m) (i+m) (by omega) (by omega) (by omega) Dr
              have Bf:T'.G2 Xs (G' (i+m) (by omega)).1 :=
               (T'.zm Zs zo (i+m) Xs).mpr (Or.inr (Or.inl rfl))
              have b4:=Q0 (G' (i+m) (by omega)) Xs (p a) Bf hpa
              rw[Kx] at b4
              intro h1
              have Xk:K' ∈ A3 reg' (p a) 1:=b4.1 ((qo _ _ _ _).mpr h1)
              rw[(qo _ _ _ _).mp Xk] at hK'0;cases hK'0
          have Ja : ∀ K' : D9 T' zo,reg' (p a) K' = 0 → reg' Xt K' ≠ 2:=by
           intro K' hK'0
           by_cases hpa:p a=Xt
           · rw[← hpa,hK'0];decide
           ·
            have G3:=Q0 (Xy F) (p a) Xt j7 (Ne.symm hpa)
            generalize xc:reg' Xt (Xy F)=c2 at yi G3
            fin_cases c2
            ·
             have Xk:K' ∈ A3 reg' Xt 0:=G3.1 ((qo _ _ _ _).mpr hK'0)
             rw[(qo _ _ _ _).mp Xk];decide
            ·
             by_cases hbot:i - 1=0
             ·
              have Zh:Xt = T'.dst zo:=by simp[Xt,w',hbot]
              rw[Zh,(eD K').2.1];decide
             ·
              have yQ:reg' (p a) (G' (i - 1) (by omega))=2:=by
               have Yt:reg' (p a) (G' (i - 1) (by omega))≠0 :=
                (K2 (p a) Z7).1 (i - 1) (by omega)
               have Wt:reg' (p a) (G' (i - 1) (by omega))≠1:=fun h1=>by
                have gX:T'.G2 Xt (G' (i - 1) (by omega)).1 :=
                 (T'.zm Zs zo (i - 1) Xt).mpr (Or.inr (Or.inl rfl))
                have yy:=Q0 (G' (i - 1) (by omega)) Xt (p a) gX hpa
                rw[h1] at yy
                exact (G3.trans yy).ne rfl
               have Xj : ∀ c:Fin 3,c≠0 → c≠1 → c=2:=by decide
               exact Xj _ Yt Wt
              have Fc:reg' (p a) (G' (i - 2) (by omega))=2:=by
               have Yt:reg' (p a) (G' (i - 2) (by omega))≠0 :=
                (K2 (p a) Z7).1 (i - 2) (by omega)
               have Wt:reg' (p a) (G' (i - 2) (by omega))≠1:=fun h1=>by
                have:=(K2 (p a) Z7).2 (i - 2) (i - 1) (by omega) (by omega) (by omega) h1
                rw[yQ] at this;cases this
               have Xj : ∀ c:Fin 3,c≠0 → c≠1 → c=2:=by decide
               exact Xj _ Yt Wt
              have Fh:T'.G2 Xt (G' (i - 2) (by omega)).1 :=
               (T'.zm Zs zo (i - 2) Xt).mpr
                (Or.inr (Or.inr (by simp[Xt,w',show i - 2+1=i - 1 by omega])))
              have b4:=Q0 (G' (i - 2) (by omega)) Xt (p a) Fh hpa
              rw[Fc] at b4
              intro h2
              have Xk:K' ∈ A3 reg' (p a) 2:=b4.1 ((qo _ _ _ _).mpr h2)
              rw[(qo _ _ _ _).mp Xk] at hK'0;cases hK'0
            · exact (yi rfl).elim
          rw[Finset.ssubset_iff_of_subset]
          ·
           obtain⟨tF,hK0L,hK0R,hK0q⟩:=aA (G' (i - 1) (by omega))
           refine⟨tF,?_,?_⟩
           ·
            rw[qo,S4 tF hK0L hK0R,hK0q]
            have jv:=(G8 (i+m) (by omega) (i - 1) (by omega)).1 (by omega)
            have jt:=(G8 (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
            rw[jv,jt];decide
           ·
            rw[qo,F5 a yg,hK0q]
            exact (K2 (p a) Z7).1 (i - 1) (by omega)
          ·
           intro K hK
           rw[qo,F5 a yg] at hK
           have wm:K≠FL:=by
            rintro rfl;rw[s4] at hK
            exact (K2 (p a) Z7).1 (i - 1) (by omega) hK
           have wl:K≠FR:=by
            rintro rfl;rw[p1] at hK
            exact (K2 (p a) Z7).1 (i - 1+m) (by omega) hK
           rw[qo,S4 K wm wl,
            if_neg (yN (Xy K) hK),if_neg (Ja (Xy K) hK)]
     ·
      have Sr:p z≠p a:=fun h=>hza (j9 z a hz_u ha_u h)
      have j7:T'.G2 (p a) (Xy F).1:=dX a F.1 Yc
      have G3:=Q0 (Xy F) (p a) (p z) j7 Sr
      rw[F5 z hz_u]
      exact jR a z ha_u hz_u _ G3
   exact⟨Xa,Y8,t5,zZ,h8⟩
  ·
   have cM:T.V=3:=by omega
   have Uv:xh ≤ 2:=by
    by_contra Zb
    have h3:3 ≤ xh:=by omega
    have Yv:w 0≠w 1:=fun h=>by
     have:=T.z6 hT qk (r:=0) (s:=1) (by omega) (by omega) h;omega
    have pu:w 0≠w 2:=fun h=>by
     have:=T.z6 hT qk (r:=0) (s:=2) (by omega) (by omega) h;omega
    have Xq:w 1≠w 2:=fun h=>by
     have:=T.z6 hT qk (r:=1) (s:=2) (by omega) (by omega) h;omega
    have dV:({A9,w 0,w 1,w 2}:Finset T.Vert).card=4:=by
     rw[m8,m8,
      m8,Finset.card_singleton]
     · simp[Xq]
     · simp[Yv,pu]
     · simp[(zy 0).symm,(zy 1).symm,(zy 2).symm]
    have Yi:=Finset.card_le_univ ({A9,w 0,w 1,w 2}:Finset T.Vert)
    rw[DartMap.V,qd] at cM
    change Fintype.card T.Vert=3 at cM
    omega
   have Ur:xh=2:=by omega
   have mV:k=1:=by omega
   have Zx:w 0≠w 1:=fun h=>by
    have:=T.z6 hT qk (r:=0) (s:=1) (by omega) (by omega) h;omega
   have qG : ∀ z:T.Vert,z=A9 ∨ z=w 0 ∨ z=w 1:=by
    have Lq:({A9,w 0,w 1}:Finset T.Vert).card=3:=by
     rw[m8,m8,Finset.card_singleton]
     · simp[Zx]
     · simp[(zy 0).symm,(zy 1).symm]
    have v6:({A9,w 0,w 1}:Finset T.Vert)=Finset.univ:=by
     apply Finset.eq_univ_of_card
     rw[Lq]
     rw[DartMap.V,qd] at cM
     exact cM.symm
    intro z
    have hz:z ∈ ({A9,w 0,w 1}:Finset T.Vert):=by rw[v6];exact Finset.mem_univ z
    simpa using hz
   let Xa:T.Vert → D9 T qk → Fin 3:=fun z _ =>
    if z=A9 then 0 else if z=w 0 then 1 else 2
   refine⟨Xa,?_,?_,?_,?_⟩
   ·
    intro F
    refine⟨?_,?_,?_⟩
    · dsimp only[Xa];change (if A9=A9 then 0 else if A9=w 0 then 1 else 2)=0;simp
    ·
     dsimp only[Xa];change (if w 0=A9 then 0 else if w 0=w 0 then 1 else 2)=1
     rw[if_neg (zy 0),if_pos rfl]
    ·
     dsimp only[Xa]
     change (if w k=A9 then 0 else if w k=w 0 then 1 else 2)=2
     rw[mV,if_neg (zy 1),if_neg Zx.symm]
   ·
    intro r hr j hj
    have vd:j=0:=by omega
    subst vd
    constructor
    ·
     intro Xh
     have Ys:r=1:=by omega
     subst Ys
     dsimp only[Xa];change (if w 1=A9 then 0 else if w 1=w 0 then 1 else 2)=2
     rw[if_neg (zy 1),if_neg Zx.symm]
    ·
     intro Yi
     have vz:r=0:=by omega
     subst vz
     dsimp only[Xa];change (if w 0=A9 then 0 else if w 0=w 0 then 1 else 2)=1
     rw[if_neg (zy 0),if_pos rfl]
   ·
    intro z hzv0
    refine⟨fun j hj => ?_,fun r s hr hs _ h1 => ?_⟩
    · dsimp only[Xa];rw[if_neg hzv0];split_ifs <;> decide
    · exact h1
   ·
    intro F a z _ hza
    have F5:Xa a F≠Xa z F:=by
     rcases qG a with rfl | rfl | rfl <;> rcases qG z with rfl | rfl | rfl
     · exact (hza rfl).elim
     · simp[Xa,zy 0]
     · simp[Xa,zy 1,Zx.symm]
     · simp[Xa,zy 0]
     · exact (hza rfl).elim
     · simp[Xa,zy 0,zy 1,Zx.symm]
     · simp[Xa,zy 1,Zx.symm]
     · simp[Xa,zy 0,zy 1,Zx.symm]
     · exact (hza rfl).elim
    rw[Finset.ssubset_iff_of_subset]
    · exact⟨F,(qo _ _ _ _).mpr rfl,by rw[qo];exact F5⟩
    · intro K _;exact (qo _ _ _ _).mpr rfl
theorem Pv {D:Type} [Fintype D] (T:DartMap D)
  (hT:T.q8) (Ym:3 ≤ T.V) :
  ∃ Xf:T.Vert → C8,z9 T.graph Xf:=by
 obtain⟨qk⟩:=hT.1.1.1
 obtain⟨Xa,_,_,_,h8⟩:=zE T hT Ym qk
 have Cv : ∀ a b z:T.Vert,T.graph.Adj a b → z≠a → z≠b →
   ∃ c:Fin 3,A3 Xa a c ⊂ A3 Xa z c ∧ A3 Xa b c ⊂ A3 Xa z c:=by
  rintro a b z ⟨_,e,rfl,rfl⟩ hza hzb
  have yZ:=T.Jn hT e
  by_cases hf:T.face e≠T.face qk
  ·
   let F:D9 T qk:=⟨T.face e,hf⟩
   refine⟨Xa z F,h8 F (T.src e) z ⟨e,rfl,rfl⟩ hza,
    h8 F (T.dst e) z ⟨T.φ e,T.src_φ e,T.face_φ e⟩ hzb⟩
  ·
   push Not at hf
   have ml : T.face (T.α e)≠T.face qk:=fun h=>yZ (hf.trans h.symm)
   let F:D9 T qk:=⟨T.face (T.α e),ml⟩
   have Fu:T.G2 (T.src e) F.1 :=
    ⟨T.φ (T.α e),by rw[T.src_φ];simp[DartMap.dst,T.α_sq],T.face_φ (T.α e)⟩
   refine⟨Xa z F,h8 F (T.src e) z Fu hza,
    h8 F (T.dst e) z ⟨T.α e,rfl,rfl⟩ hzb⟩
 let f:T.Vert → Fin 3 → ℝ := fun v c=>((A3 Xa v c).card : ℝ)
 let C : ℝ := (Fintype.card (D9 T qk) : ℝ)
 have aT : ∀ v:T.Vert,f v 0+f v 1+f v 2=C:=by
  intro v
  have uo:Fintype.card (D9 T qk) = ∑ c:Fin 3,(A3 Xa v c).card:=by
   simpa[A3] using (Finset.card_eq_sum_card_fiberwise (f:=Xa v)
    (s:=Finset.univ) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _))
  rw[Fin.sum_univ_three] at uo
  dsimp only[f,C]
  exact_mod_cast uo.symm
 have Z1 : ∀ a b z:T.Vert,T.graph.Adj a b → z≠a → z≠b →
   ∃ c:Fin 3,f a c < f z c ∧ f b c < f z c:=by
  intro a b z Wu hza hzb
  obtain⟨c,hca,hcb⟩:=Cv a b z Wu hza hzb
  exact⟨c,Nat.cast_lt.mpr (Finset.card_lt_card hca),Nat.cast_lt.mpr (Finset.card_lt_card hcb)⟩
 let Xf:T.Vert → C8:=fun v=>WithLp.toLp 2 ![f v 0,f v 1]
 have Ah : ∀ v:T.Vert,Xf v 0=f v 0:=fun _ => rfl
 have Sc : ∀ v:T.Vert,Xf v 1=f v 1:=fun _ => rfl
 have l9 : ∀ (s t s' t' : ℝ) (u v x y:T.Vert),
   s+t=1 → s' + t' = 1 →
   s • Xf u+t • Xf v=s' • Xf x+t' • Xf y →
   ∀ c:Fin 3,s * f u c+t * f v c=s' * f x c+t' * f y c:=by
  intro s t s' t' u v x y hst hst' Wq c
  have h0:s * f u 0+t * f v 0=s' * f x 0+t' * f y 0:=by
   have:=congrArg (fun p:C8=>p 0) Wq;simpa[Ah] using this
  have h1:s * f u 1+t * f v 1=s' * f x 1+t' * f y 1:=by
   have:=congrArg (fun p:C8=>p 1) Wq;simpa[Sc] using this
  fin_cases c
  · exact h0
  · exact h1
  ·
   have nd:s * (f u 0+f u 1+f u 2)=s * C:=by rw[aT u]
   have xy:t * (f v 0+f v 1+f v 2)=t * C:=by rw[aT v]
   have vl:s' * (f x 0+f x 1+f x 2)=s' * C:=by rw[aT x]
   have vk:t' * (f y 0+f y 1+f y 2)=t' * C:=by rw[aT y]
   have nw:(s+t) * C=(s' + t') * C:=by rw[hst,hst']
   change s * f u 2+t * f v 2=s' * f x 2+t' * f y 2
   linarith
 have Ya:Function.Injective Xf:=by
  intro u v Kz
  by_contra Wz
  have Af : ∃ a:T.Vert,T.graph.Adj u a ∧ a≠v:=by
   induction u using Quotient.ind with
   | _ du =>
    change ∃ a:T.Vert,T.graph.Adj (T.src du) a ∧ a≠v
    have S2:=T.aG hT (T.src du)
    have Yv:T.dst ((T.σ ^ 0) du)≠T.dst ((T.σ ^ 1) du):=fun h=>by
     have:=T.z6 hT du (r:=0) (s:=1) (by omega) (by omega) h;omega
    by_cases h0:T.dst ((T.σ ^ 0) du)≠v
    · exact⟨T.dst ((T.σ ^ 0) du),(T.mN hT du _).mpr ⟨0,by omega,rfl⟩,h0⟩
    ·
     push Not at h0
     exact⟨T.dst ((T.σ ^ 1) du),(T.mN hT du _).mpr ⟨1,by omega,rfl⟩,
      fun h1=>Yv (h0.trans h1.symm)⟩
  obtain⟨a,hua,hav⟩:=Af
  obtain⟨c,hcu,_⟩:=Z1 u a v hua (Ne.symm Wz) (Ne.symm hav)
  have pm:f u c=f v c:=by
   have:=l9 1 0 1 0 u u v v (by ring) (by ring) (by simpa using Kz) c
   linarith
  linarith
 refine⟨Xf,Ya,?_,?_⟩
 ·
  rintro u v Wz w ⟨s,t,hs,ht,hst,Wq⟩
  have kw:w≠u:=by
   intro zK;rw[zK] at Wq
   have pn:Xf v=Xf u:=by
    have h1:t • (Xf v - Xf u)=0:=by
     have:s • Xf u+t • Xf v - (s+t) • Xf u=0:=by rw[hst,one_smul,Wq,sub_self]
     rw[add_smul] at this
     simpa[smul_sub] using this
    have h2:Xf v - Xf u=0:=(smul_eq_zero.mp h1).resolve_left (ne_of_gt ht)
    exact sub_eq_zero.mp h2
   exact Wz.ne (Ya pn.symm)
  have xz:w≠v:=by
   intro zM;rw[zM] at Wq
   have jy : Xf u=Xf v:=by
    have h1:s • (Xf u - Xf v)=0:=by
     have:s • Xf u+t • Xf v - (s+t) • Xf v=0:=by rw[hst,one_smul,Wq,sub_self]
     rw[add_smul] at this
     simpa[smul_sub] using this
    have h2:Xf u - Xf v=0:=(smul_eq_zero.mp h1).resolve_left (ne_of_gt hs)
    exact sub_eq_zero.mp h2
   exact Wz.ne (Ya jy)
  obtain⟨c,hcu,hcv⟩:=Z1 u v w Wz kw xz
  have pm:s * f u c+t * f v c=f w c:=by
   have:=l9 s t 1 0 u v w w hst (by ring) (by simpa using Wq) c
   linarith
  have h1:s * f u c < s * f w c:=mul_lt_mul_of_pos_left hcu hs
  have h2:t * f v c < t * f w c:=mul_lt_mul_of_pos_left hcv ht
  have h3:(s+t) * f w c=f w c:=by rw[hst,one_mul]
  linarith
 ·
  intro u v x y Wz Wv Ws
  rw[Set.disjoint_left]
  rintro p ⟨s,t,hs,ht,hst,yk⟩ ⟨s',t',hs',ht',hst',wt⟩
  have Wq:s • Xf u+t • Xf v=s' • Xf x+t' • Xf y:=yk.trans wt.symm
  have bM : ∀ (a b c:T.Vert) (Y7 F2 Y4 F4 : ℝ),
    T.graph.Adj a b → T.graph.Adj a c → b≠c →
    0 < Y7 → 0 < F2 → Y7+F2=1 →
    0 < Y4 → 0 < F4 → Y4+F4=1 →
    Y7 • Xf a+F2 • Xf b=Y4 • Xf a+F4 • Xf c → False:=by
   intro a b c Y7 F2 Y4 F4 Wu hac hbc Zl ht1 hst1 Zz ym hst2 heq'
   obtain⟨c1,h1a,h1b⟩:=Z1 a b c Wu hac.ne.symm hbc.symm
   obtain⟨c2,h2a,h2c⟩:=Z1 a c b hac Wu.ne.symm hbc
   have jc:=l9 Y7 F2 Y4 F4 a b a c hst1 hst2 heq' c1
   have mz:=l9 Y7 F2 Y4 F4 a b a c hst1 hst2 heq' c2
   have pc:F4 < F2:=by
    have h1:F2 * (f b c1 - f a c1)=F4 * (f c c1 - f a c1):=by
     have wr : Y7=1 - F2:=by linarith
     have vb : Y4=1 - F4:=by linarith
     rw[wr,vb] at jc;linarith
    have h2:F2 * (f b c1 - f a c1) < F2 * (f c c1 - f a c1) :=
     mul_lt_mul_of_pos_left (by linarith) ht1
    have h3:F4 * (f c c1 - f a c1) < F2 * (f c c1 - f a c1):=by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)
   have ub:F2 < F4:=by
    have h1:F4 * (f c c2 - f a c2)=F2 * (f b c2 - f a c2):=by
     have wr : Y7=1 - F2:=by linarith
     have vb : Y4=1 - F4:=by linarith
     rw[wr,vb] at mz;linarith
    have h2:F4 * (f c c2 - f a c2) < F4 * (f b c2 - f a c2) :=
     mul_lt_mul_of_pos_left (by linarith) ym
    have h3:F2 * (f b c2 - f a c2) < F4 * (f b c2 - f a c2):=by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)
   linarith
  by_cases Yy:u=x
  ·
   subst Yy
   have wf:v≠y:=fun h=>Ws (by rw[h])
   exact bM u v y s t s' t' Wz Wv wf hs ht hst hs' ht' hst' Wq
  ·
   by_cases huy:u=y
   ·
    subst huy
    have wh:v≠x:=fun h=>Ws (by rw[h,Sym2.eq_swap])
    exact bM u v x s t t' s' Wz Wv.symm wh hs ht hst ht' hs' (by linarith)
     (by rw[add_comm (t' • Xf u)];exact Wq)
   ·
    by_cases wh:v=x
    ·
     subst wh
     have we : u≠y:=fun h=>Ws (by rw[h,Sym2.eq_swap])
     exact bM v u y t s s' t' Wz.symm Wv we ht hs (by linarith) hs' ht' hst'
      (by rw[add_comm (t • Xf v)];exact Wq)
    ·
     by_cases wf:v=y
     ·
      subst wf
      have yp : u≠x:=fun h=>Ws (by rw[h])
      exact bM v u x t s t' s' Wz.symm Wv.symm yp ht hs (by linarith) ht' hs'
       (by linarith) (by rw[add_comm (t • Xf v),add_comm (t' • Xf v)];exact Wq)
     ·
      obtain⟨cx,Yb,Yk⟩:=Z1 u v x Wz (Ne.symm Yy) (Ne.symm wh)
      obtain⟨cy,Zu,hyv⟩:=Z1 u v y Wz (Ne.symm huy) (Ne.symm wf)
      obtain⟨cu,yp,we⟩:=Z1 x y u Wv Yy huy
      obtain⟨cv,yt,hvy'⟩:=Z1 x y v Wv wh wf
      have mm:cx≠cy:=by
       rintro rfl
       have h:=l9 s t s' t' u v x y hst hst' Wq cx
       have h1:s * f u cx < s * f x cx:=mul_lt_mul_of_pos_left Yb hs
       have h2:t * f v cx < t * f x cx:=mul_lt_mul_of_pos_left Yk ht
       have h3:s * f u cx < s * f y cx:=mul_lt_mul_of_pos_left Zu hs
       have h4:t * f v cx < t * f y cx:=mul_lt_mul_of_pos_left hyv ht
       have Xi:(s+t) * f x cx=f x cx:=by rw[hst,one_mul]
       have Xu:(s+t) * f y cx=f y cx:=by rw[hst,one_mul]
       have Rc:s * f u cx+t * f v cx < f x cx:=by linarith
       have Fx:s * f u cx+t * f v cx < f y cx:=by linarith
       have h5:s' * (s * f u cx+t * f v cx) < s' * f x cx :=
        mul_lt_mul_of_pos_left Rc hs'
       have h6:t' * (s * f u cx+t * f v cx) < t' * f y cx :=
        mul_lt_mul_of_pos_left Fx ht'
       have h7:(s' + t') * (s * f u cx+t * f v cx)=s * f u cx+t * f v cx:=by
        rw[hst',one_mul]
       linarith
      have jm:cu≠cv:=by
       rintro rfl
       have h:=l9 s t s' t' u v x y hst hst' Wq cu
       have h1:s' * f x cu < s' * f u cu:=mul_lt_mul_of_pos_left yp hs'
       have h2:t' * f y cu < t' * f u cu:=mul_lt_mul_of_pos_left we ht'
       have h3:s' * f x cu < s' * f v cu:=mul_lt_mul_of_pos_left yt hs'
       have h4:t' * f y cu < t' * f v cu:=mul_lt_mul_of_pos_left hvy' ht'
       have yz:(s' + t') * f u cu=f u cu:=by rw[hst',one_mul]
       have Zr:(s' + t') * f v cu=f v cu:=by rw[hst',one_mul]
       have Fk:s' * f x cu+t' * f y cu < f u cu:=by linarith
       have Qk:s' * f x cu+t' * f y cu < f v cu:=by linarith
       have h5:s * (s' * f x cu+t' * f y cu) < s * f u cu :=
        mul_lt_mul_of_pos_left Fk hs
       have h6:t * (s' * f x cu+t' * f y cu) < t * f v cu :=
        mul_lt_mul_of_pos_left Qk ht
       have h7:(s+t) * (s' * f x cu+t' * f y cu)=s' * f x cu+t' * f y cu:=by
        rw[hst,one_mul]
       linarith
      have kq:cx≠cu:=by rintro rfl;linarith
      have js:cx≠cv:=by rintro rfl;linarith
      have na:cy≠cu:=by rintro rfl;linarith
      have jb:cy≠cv:=by rintro rfl;linarith
      fin_cases cx <;> fin_cases cy <;> fin_cases cu <;> fin_cases cv <;>
       first | exact mm rfl | exact jm rfl | exact kq rfl |
           exact js rfl | exact na rfl | exact jb rfl
end
end StraightLine
section BridgeToIsPlanar
open scoped unitInterval
private def kB:C8 →ₗ[ℝ] ℝ × ℝ where
 toFun p:=(p 0,p 1)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
private lemma eA:Function.Injective kB:=by
 intro p q h
 ext i
 fin_cases i
 · exact congrArg Prod.fst h
 · exact congrArg Prod.snd h
lemma qdf {V:Type} {G:SimpleGraph V} {J0:V → C8}
  (h:z9 G J0):OMA.S_opg_high_connectivity_no_k_n.IsPlanar G:=by
 classical
 obtain⟨wU,Jk,Cp⟩:=h
 let Xf:V → ℝ × ℝ := fun v=>kB (J0 v)
 have Ya:Function.Injective Xf:=eA.comp wU
 let ep:G.edgeSet → V × V:=fun e=>Quot.out e.1
 have dD : ∀ e:G.edgeSet,s((ep e).1,(ep e).2)=e.1:=fun e=>Quot.out_eq e.1
 have bT : ∀ e:G.edgeSet,G.Adj (ep e).1 (ep e).2:=fun e=>by
  have Xk:s((ep e).1,(ep e).2) ∈ G.edgeSet:=by rw[dD e];exact e.2
  exact G.mem_edgeSet.mp Xk
 let wo:G.edgeSet → C(unitInterval,ℝ × ℝ):=fun e =>
  {
   toFun:=fun t=>(1 - (t : ℝ)) • Xf (ep e).1+(t : ℝ) • Xf (ep e).2
   continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
     (continuous_subtype_val.smul continuous_const) }
 have x2 : ∀ (e:G.edgeSet) (t:unitInterval),
   wo e t=kB ((1 - (t : ℝ)) • J0 (ep e).1+(t : ℝ) • J0 (ep e).2):=by
  intro e t
  simp[wo,Xf,map_add,map_smul]
 have gK : ∀ (e:G.edgeSet) (t:unitInterval),(t : ℝ) ∈ Set.Ioo 0 1 →
   (1 - (t : ℝ)) • J0 (ep e).1+(t : ℝ) • J0 (ep e).2 ∈
    openSegment ℝ (J0 (ep e).1) (J0 (ep e).2):=by
  intro e t ht
  exact⟨1 - (t : ℝ),(t : ℝ),by linarith [ht.2],ht.1,by ring,rfl⟩
 refine⟨Xf,wo,Ya,?_,?_,?_,?_⟩
 ·
  intro e s t hst
  have h1:=eA ((x2 e s).symm.trans (hst.trans (x2 e t)))
  have K9:((s : ℝ) - (t : ℝ)) • (J0 (ep e).2 - J0 (ep e).1)=0:=by
   have h2:((1 - (s : ℝ)) • J0 (ep e).1+(s : ℝ) • J0 (ep e).2) -
     ((1 - (t : ℝ)) • J0 (ep e).1+(t : ℝ) • J0 (ep e).2)=0:=sub_eq_zero.mpr h1
   calc
    ((s : ℝ) - (t : ℝ)) • (J0 (ep e).2 - J0 (ep e).1)
     = ((1 - (s : ℝ)) • J0 (ep e).1+(s : ℝ) • J0 (ep e).2) -
      ((1 - (t : ℝ)) • J0 (ep e).1+(t : ℝ) • J0 (ep e).2):=by module
    _ = 0:=h2
  rcases smul_eq_zero.mp K9 with hst0 | hp0
  · exact Subtype.ext (sub_eq_zero.mp hst0)
  · exact ((bT e).ne (wU (sub_eq_zero.mp hp0)).symm).elim
 ·
  intro e
  have h0:wo e 0=Xf (ep e).1:=by simp[wo]
  have h1:wo e 1=Xf (ep e).2:=by simp[wo]
  rw[h0,h1,← dD e]
  rfl
 ·
  intro e t ht v Wq
  have h1:=eA ((x2 e t).symm.trans Wq)
  exact Jk (ep e).1 (ep e).2 (bT e) v (h1 ▸ gK e t ht)
 ·
  intro e f hef s t hs ht Wq
  have h1:=eA ((x2 e s).symm.trans (Wq.trans (x2 f t)))
  have dT:s((ep e).1,(ep e).2)≠s((ep f).1,(ep f).2):=by
   rw[dD e,dD f]
   exact fun h=>hef (Subtype.ext h)
  have jp:=Cp (ep e).1 (ep e).2 (ep f).1 (ep f).2 (bT e) (bT f) dT
  exact Set.disjoint_left.mp jp (gK e s hs) (h1.symm ▸ gK f t ht)
theorem qhz {V:Type} [Fintype V] (G:SimpleGraph V)
  (Ym:3 ≤ Fintype.card V) {D:Type} [Fintype D] (qh:DartMap D)
  (D7:qh.qj) (C7:V ≃ qh.Vert)
  (g3 : ∀ u v,G.Adj u v → qh.graph.Adj (C7 u) (C7 v)) :
  OMA.S_opg_high_connectivity_no_k_n.IsPlanar G:=by
 classical
 have lS:3 ≤ qh.V:=by
  rw[DartMap.V,PermCycles.qd,← Fintype.card_congr C7]
  exact Ym
 obtain⟨A8,_,qi,E6,H7,D8,a2⟩ :=
  Triangulate.dB qh D7 lS
 have lC:3 ≤ qi.V:=by
  rw[DartMap.V,PermCycles.qd,← Fintype.card_congr D8]
  rw[DartMap.V,PermCycles.qd] at lS
  exact lS
 obtain⟨g6,_,T,hT,ι,hι⟩ :=
  Triangulate.Sd qi E6 H7 lC
 have ny:3 ≤ T.V:=by
  rw[DartMap.V,PermCycles.qd]
  rw[DartMap.V,PermCycles.qd] at lC
  exact lC.trans (Fintype.card_le_of_injective ι ι.injective)
 obtain⟨Xf,Xr⟩:=StraightLine.Pv T hT ny
 let f:V → T.Vert:=fun v => ι (D8 (C7 v))
 have Dm:Function.Injective f := ι.injective.comp (D8.injective.comp C7.injective)
 have Nh : ∀ u v:V,G.Adj u v → T.graph.Adj (f u) (f v):=fun u v Wz =>
  hι _ _ ((a2 _ _).mp (g3 u v Wz))
 exact qdf (Bk f Dm Nh Xr)
end BridgeToIsPlanar
end A1
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
abbrev K5:SimpleGraph (Fin 5) := ⊤
abbrev K33:SimpleGraph (Fin 3 ⊕ Fin 3):=completeBipartiteGraph (Fin 3) (Fin 3)
def zz {V:Type} (G:SimpleGraph V):Prop :=
 ¬ IsMinor K5 G ∧ ¬ IsMinor K33 G
lemma qiq {V:Type} (G:SimpleGraph V) (S:Set V) :
  IsMinor (G.induce S) G:=by
 refine⟨fun u=>{u.1},fun u=>⟨u.1,rfl⟩,fun u v Wz => ?_,fun u => ?_,fun u v Wz=>⟨u.1,rfl,v.1,rfl,Wz⟩⟩
 · rw[Set.disjoint_singleton];exact fun h=>Wz (Subtype.ext h)
 ·
  have:Nonempty ({u.1}:Set V):=⟨⟨u.1,rfl⟩⟩
  exact⟨fun a b=>by rw[show a=⟨u.1,rfl⟩ from Subtype.ext a.2,show b=⟨u.1,rfl⟩ from Subtype.ext b.2]⟩
lemma tW {d3 g9 V:Type} {wL:SimpleGraph d3} {gT:SimpleGraph g9}
  {G:SimpleGraph V} (Xq:IsMinor wL gT) (Yg:IsMinor gT G) :
  IsMinor wL G:=by
 obtain⟨F9,j3,Jd,y7,N9⟩:=Xq
 obtain⟨g4,l8,yT,mF,G6⟩:=Yg
 let B:d3 → Set V:=fun w => ⋃ u ∈ F9 w,g4 u
 refine⟨B,?_,?_,?_,?_⟩
 ·
  intro w
  obtain⟨u,hu⟩:=j3 w
  obtain⟨v,hv⟩:=l8 u
  exact⟨v,Set.mem_biUnion hu hv⟩
 ·
  intro w w' hww'
  rw[Set.disjoint_left]
  intro v La Es
  rcases Set.mem_iUnion₂.mp La with ⟨C0,Fl,Ct⟩
  rcases Set.mem_iUnion₂.mp Es with ⟨C6,Sg,xQ⟩
  have hA:C0≠C6:=fun h=>Set.disjoint_left.mp (Jd w w' hww') Fl (h ▸ Sg)
  exact Set.disjoint_left.mp (yT C0 C6 hA) Ct xQ
 ·
  intro w
  obtain⟨K7,P9⟩:=j3 w
  obtain⟨A9,t1⟩:=l8 K7
  have Rb:A9 ∈ B w:=Set.mem_biUnion P9 t1
  have mY : ∀ (u:g9) (hu:u ∈ F9 w) (x y:V) (hx:x ∈ g4 u) (hy:y ∈ g4 u),
    (G.induce (B w)).Reachable ⟨x,Set.mem_biUnion hu hx⟩ ⟨y,Set.mem_biUnion hu hy⟩:=by
   intro u hu x y hx hy
   let xj:G.induce (g4 u) →g G.induce (B w):=⟨fun z=>⟨z.1,Set.mem_biUnion hu z.2⟩,fun h=>h⟩
   exact Reachable.map xj ((mF u).preconnected ⟨x,hx⟩ ⟨y,hy⟩)
  have Ey : ∀ {a b:F9 w},(gT.induce (F9 w)).Walk a b →
    ∀ (x y:V) (hx:x ∈ g4 a.1) (hy:y ∈ g4 b.1),
     (G.induce (B w)).Reachable ⟨x,Set.mem_biUnion a.2 hx⟩ ⟨y,Set.mem_biUnion b.2 hy⟩:=by
   intro a b wk
   induction wk with
   | @nil u=>intro x y hx hy;exact mY u.1 u.2 x y hx hy
   | @cons p q _ hpq _ ih =>
    intro x y hx hy
    obtain⟨xp,hxp,xq,hxq,hpxq⟩:=G6 p.1 q.1 hpq
    have r2:(G.induce (B w)).Reachable ⟨xp,Set.mem_biUnion p.2 hxp⟩ ⟨xq,Set.mem_biUnion q.2 hxq⟩ :=
     Adj.reachable (show (G.induce (B w)).Adj _ _ from hpxq)
    exact ((mY p.1 p.2 x xp hx hxp).trans r2).trans (ih xq y hxq hy)
  have:Nonempty (B w):=⟨⟨A9,Rb⟩⟩
  refine⟨fun p q => ?_⟩
  rcases Set.mem_iUnion₂.mp p.2 with ⟨up,hup,hvp⟩
  rcases Set.mem_iUnion₂.mp q.2 with ⟨uq,huq,hvq⟩
  obtain⟨wk⟩:=(y7 w).preconnected ⟨up,hup⟩ ⟨uq,huq⟩
  exact Ey wk p.1 q.1 hvp hvq
 ·
  intro w w' hww'
  obtain⟨u,hu,u',hu',huu'⟩:=N9 w w' hww'
  obtain⟨x,hx,y,hy,Wv⟩:=G6 u u' huu'
  exact⟨x,Set.mem_biUnion hu hx,y,Set.mem_biUnion hu' hy,Wv⟩
lemma qa8 {W V:Type} {H:SimpleGraph W} {G:SimpleGraph V}
  (hm:IsMinor H G) (hg:zz G):zz H :=
 ⟨fun h=>hg.1 (tW h hm),fun h=>hg.2 (tW h hm)⟩
def zv {V:Type} (a b:V):SimpleGraph V :=
 SimpleGraph.fromEdgeSet {s(a,b)}
lemma qz {V:Type} {a b x y:V} (Wu:a≠b) :
  (zv a b).Adj x y ↔ (x=a ∧ y=b) ∨ (x=b ∧ y=a):=by
 rw[zv,SimpleGraph.fromEdgeSet_adj,Set.mem_singleton_iff,Sym2.eq_iff]
 exact⟨And.left,fun h=>⟨h,by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exacts[Wu,Wu.symm]⟩⟩
private lemma tV {W V:Type} {H:SimpleGraph W} {G:SimpleGraph V}
  {a b:V} (Wu:a≠b) (B:W → Set V)
  (Ws : ∀ w,(B w).Nonempty)
  (F1 : ∀ B5 C3,B5≠C3 → Disjoint (B B5) (B C3))
  (B2 : ∀ w,((G ⊔ zv a b).induce (B w)).Connected)
  (hadj : ∀ B5 C3,H.Adj B5 C3 → ∃ x ∈ B B5,∃ y ∈ B C3,(G ⊔ zv a b).Adj x y)
  (T:Set V) (c d:V) (hc:c ∈ T) (hd:d ∉ T)
  (heb:s(c,d)=s(a,b))
  (hcrossT : ∀ x y,x ∈ T → y ∉ T → (G ⊔ zv a b).Adj x y → x=c ∧ y=d)
  (B0:W) (e8:c ∈ B B0) (hallT : ∀ w,w≠B0 → B w ⊆ T) :
  IsMinor H G:=by
 let G' := G ⊔ zv a b
 have eV : ∀ {x y:V},x ∈ T → y ∈ T → G'.Adj x y → G.Adj x y:=by
  intro x y hx hy Wv
  rcases Wv with hG | hE
  · exact hG
  ·
   exfalso
   have Xk:s(x,y)=s(c,d):=by
    rw[heb]
    rcases (qz Wu).mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact Sym2.eq_swap
   rcases Sym2.eq_iff.mp Xk with ⟨_,rfl⟩ | ⟨rfl,_⟩
   · exact hd hy
   · exact hd hx
 have Ab:(G.induce (B B0∩T)).Connected:=by
  have gJ : ∀ {p q:B B0},(G'.induce (B B0)).Walk p q →
    (∀ (hp:p.1 ∈ T) (hq:q.1 ∈ T),
     (G.induce (B B0∩T)).Reachable ⟨p.1,p.2,hp⟩ ⟨q.1,q.2,hq⟩) ∧
    (p.1 ∉ T → ∀ (hq:q.1 ∈ T),
     (G.induce (B B0∩T)).Reachable ⟨c,e8,hc⟩ ⟨q.1,q.2,hq⟩):=by
   intro p q wk
   induction wk with
   | @nil _ => exact⟨fun _ _ => .rfl,fun h1 h2=>(h1 h2).elim⟩
   | @cons x y _ Wv _ ih =>
    by_cases hx:x.1 ∈ T <;> by_cases hy:y.1 ∈ T
    ·
     refine⟨fun hp hq=>(Adj.reachable (show (G.induce (B B0∩T)).Adj
      ⟨x.1,x.2,hp⟩ ⟨y.1,y.2,hy⟩ from eV hx hy Wv)).trans (ih.1 hy hq),
      fun hnx=>(hnx hx).elim⟩
    ·
     obtain⟨hxc,_⟩:=hcrossT x.1 y.1 hx hy Wv
     refine⟨fun hp hq=>by
      have Wr:(⟨x.1,x.2,hp⟩ : ↑(B B0∩T))=⟨c,e8,hc⟩:=Subtype.ext hxc
      rw[Wr];exact ih.2 hy hq,fun hnx=>(hnx hx).elim⟩
    ·
     obtain⟨hyc,_⟩:=hcrossT y.1 x.1 hy hx Wv.symm
     refine⟨fun hp=>(hx hp).elim,fun _ hq=>by
      have Wr:(⟨y.1,y.2,hy⟩ : ↑(B B0∩T))=⟨c,e8,hc⟩:=Subtype.ext hyc
      rw[← Wr];exact ih.1 hy hq⟩
    · exact⟨fun hp=>(hx hp).elim,fun _ hq=>ih.2 hy hq⟩
  have:Nonempty ↑(B B0∩T):=⟨⟨c,e8,hc⟩⟩
  refine⟨fun p q => ?_⟩
  obtain⟨wk⟩:=(B2 B0).preconnected ⟨p.1,p.2.1⟩ ⟨q.1,q.2.1⟩
  exact (gJ wk).1 p.2.2 q.2.2
 let B' : W → Set V:=fun w=>if w=B0 then B B0∩T else B w
 refine⟨B',?_,?_,?_,?_⟩
 ·
  intro w;by_cases hw:w=B0
  · subst w;dsimp[B'];rw[if_pos rfl];exact⟨c,e8,hc⟩
  · dsimp[B'];rw[if_neg hw];exact Ws w
 ·
  intro B5 C3 Xq
  have pU : ∀ w,B' w ⊆ B w:=fun w=>by
   by_cases h:w=B0 <;> simp[B',h,Set.inter_subset_left]
  exact Set.disjoint_of_subset (pU B5) (pU C3) (F1 B5 C3 Xq)
 ·
  intro w;by_cases hw:w=B0
  · subst w;dsimp only[B'];rw[if_pos rfl];exact Ab
  ·
   dsimp only[B'];rw[if_neg hw]
   have Wr:=hallT w hw
   have Wq:G.induce (B w)=G'.induce (B w):=by
    ext x y;simp only[induce_adj]
    exact⟨Or.inl,fun h=>eV (Wr x.2) (Wr y.2) h⟩
   rw[Wq];exact B2 w
 ·
  intro B5 C3 hadj12
  obtain⟨x,hx,y,hy,Wv⟩:=hadj B5 C3 hadj12
  have je:x ∈ T:=by
   by_cases Zh:B5=B0
   ·
    subst B5
    have Zq:C3≠B0:=hadj12.ne.symm
    have kg:y ∈ T:=hallT C3 Zq hy
    by_contra hnx
    obtain⟨rfl,_⟩:=hcrossT y x kg hnx Wv.symm
    exact Set.disjoint_left.mp (F1 C3 B0 Zq) hy e8
   · exact hallT B5 Zh hx
  have kg:y ∈ T:=by
   by_cases Zq:C3=B0
   ·
    subst C3
    have Zh:B5≠B0:=hadj12.ne
    by_contra hny
    obtain⟨rfl,_⟩:=hcrossT x y je hny Wv
    exact Set.disjoint_left.mp (F1 B5 B0 Zh) hx e8
   · exact hallT C3 Zq hy
  refine⟨x,?_,y,?_,eV je kg Wv⟩
  · by_cases h1:B5=B0 <;> [exact (by subst B5;simp[B',hx,je]);exact (by simp[B',h1,hx])]
  · by_cases h2:C3=B0 <;> [exact (by subst C3;simp[B',hy,kg]);exact (by simp[B',h2,hy])]
lemma rS {W V:Type} {H:SimpleGraph W} {G:SimpleGraph V}
  (S2 : ∀ w:W,∃ C0 C6:W,C0≠C6 ∧ H.Adj w C0 ∧ H.Adj w C6)
  (h2conn : ∀ B0:W,(H.induce ({B0}ᶜ : Set W)).Connected)
  (S:Set V) (Yw : ∀ x ∈ S,∀ y ∉ S,¬ G.Adj x y)
  {a b:V} (ha:a ∈ S) (hb:b ∉ S)
  (hm:IsMinor H (G ⊔ zv a b)):IsMinor H G:=by
 have Wu:a≠b:=fun h=>hb (h ▸ ha)
 let G' := G ⊔ zv a b
 have y2 : ∀ x y:V,x ∈ S → y ∉ S → G'.Adj x y → x=a ∧ y=b:=by
  intro x y hx hy Wv
  rcases Wv with hG | hE
  · exact (Yw x hx y hy hG).elim
  ·
   rcases (qz Wu).mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact⟨rfl,rfl⟩
   · exact (hb hx).elim
 obtain⟨B,Ws,F1,B2,hadj⟩:=hm
 have pP : ∀ w:W,(B w∩S).Nonempty → (B w∩Sᶜ).Nonempty → a ∈ B w ∧ b ∈ B w:=by
  intro w ⟨x,hxB,hxS⟩ ⟨y,Zd,vk⟩
  obtain⟨wk⟩:=(B2 w).preconnected ⟨x,hxB⟩ ⟨y,Zd⟩
  have Tv : ∀ {p q:B w},(G'.induce (B w)).Walk p q →
    p.1 ∈ S → q.1 ∉ S → a ∈ B w ∧ b ∈ B w:=by
   intro p q wk'
   induction wk' with
   | @nil _ => intro h1 h2;exact (h2 h1).elim
   | @cons u v _ Wz _ ih =>
    intro hu hvq
    by_cases hv:v.1 ∈ S
    · exact ih hv hvq
    ·
     obtain⟨r1,r2⟩:=y2 u.1 v.1 hu hv Wz
     exact⟨r1 ▸ u.2,r2 ▸ v.2⟩
  exact Tv wk hxS vk
 by_cases lB : ∃ B0:W,a ∈ B B0 ∧ b ∈ B B0
 ·
  obtain⟨B0,mJ,Al⟩:=lB
  have S5 : ∀ w:W,w≠B0 → B w ⊆ S ∨ B w ⊆ Sᶜ := by
   intro w hw
   by_contra h;push Not at h
   obtain⟨x,hxB,vl⟩:=Set.not_subset.mp h.1
   obtain⟨y,Zd,hynC⟩:=Set.not_subset.mp h.2
   obtain⟨haw,_⟩:=pP w ⟨y,Zd,by simpa using hynC⟩ ⟨x,hxB,vl⟩
   exact Set.disjoint_left.mp (F1 w B0 hw) haw mJ
  have Ep : ∀ B5 C3:W,B5≠B0 → C3≠B0 → B B5 ⊆ S → B C3 ⊆ Sᶜ → ¬ H.Adj B5 C3:=by
   intro B5 C3 Zh _ h1 h2 hadj12
   obtain⟨x,hx,y,hy,Wv⟩:=hadj B5 C3 hadj12
   obtain⟨rfl,_⟩:=y2 x y (h1 hx) (h2 hy) Wv
   exact Set.disjoint_left.mp (F1 B5 B0 Zh) hx mJ
  have Bu:(∀ w,w≠B0 → B w ⊆ S) ∨ (∀ w,w≠B0 → B w ⊆ Sᶜ):=by
   by_contra h;push Not at h
   obtain⟨⟨B5,Zh,hnw1⟩,⟨C3,Zq,hnw2⟩⟩:=h
   have mi:B B5 ⊆ Sᶜ := (S5 B5 Zh).resolve_left hnw1
   have mg:B C3 ⊆ S:=(S5 C3 Zq).resolve_right hnw2
   obtain⟨wk⟩:=(h2conn B0).preconnected ⟨C3,Zq⟩ ⟨B5,Zh⟩
   have Js : ∀ {p q:({B0}ᶜ : Set W)},(H.induce ({B0}ᶜ : Set W)).Walk p q →
     B p.1 ⊆ S → B q.1 ⊆ S:=by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons u v _ Wz _ ih =>
     intro hu
     rcases S5 v.1 v.2 with hvS | xy
     · exact ih hvS
     · exact (Ep u.1 v.1 u.2 v.2 hu xy Wz).elim
   obtain⟨x,hx⟩:=Ws B5
   exact mi hx (Js wk mg hx)
  rcases Bu with hallS | hallC
  · exact tV Wu B Ws F1 B2 hadj S a b ha hb rfl y2 B0 mJ hallS
  ·
   exact tV Wu B Ws F1 B2 hadj Sᶜ b a hb (by simpa using ha)
    Sym2.eq_swap (fun x y vl hynC Wv=>by
     obtain⟨r2,r1⟩:=y2 y x (by simpa using hynC) vl Wv.symm
     exact⟨r1,r2⟩) B0 Al hallC
 ·
  push Not at lB
  have S5 : ∀ w:W,B w ⊆ S ∨ B w ⊆ Sᶜ := by
   intro w;by_contra h;push Not at h
   obtain⟨x,hxB,vl⟩:=Set.not_subset.mp h.1
   obtain⟨y,Zd,hynC⟩:=Set.not_subset.mp h.2
   obtain⟨haw,vw⟩:=pP w ⟨y,Zd,by simpa using hynC⟩ ⟨x,hxB,vl⟩
   exact lB w haw vw
  have Co : ∀ w:W,(G.induce (B w)).Connected:=by
   intro w
   have Wq:G.induce (B w)=G'.induce (B w):=by
    ext x y;simp only[induce_adj]
    refine⟨Or.inl,fun h => ?_⟩
    rcases h with hG | hE
    · exact hG
    ·
     rcases S5 w with hwS | uh <;>
      rcases (qz Wu).mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     exacts[(hb (hwS y.2)).elim,(hb (hwS x.2)).elim,(uh x.2 ha).elim,(uh y.2 ha).elim]
   rw[Wq];exact B2 w
  by_cases D1:(∀ w,B w ⊆ S) ∨ (∀ w,B w ⊆ Sᶜ)
  ·
   refine⟨B,Ws,F1,Co,fun B5 C3 hadj12 => ?_⟩
   obtain⟨x,hx,y,hy,Wv⟩:=hadj B5 C3 hadj12
   refine⟨x,hx,y,hy,?_⟩
   rcases Wv with hG | hE
   · exact hG
   ·
    rcases D1 with hallS | hallC <;>
     rcases (qz Wu).mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts[(hb (hallS C3 hy)).elim,(hb (hallS B5 hx)).elim,(hallC B5 hx ha).elim,(hallC C3 hy ha).elim]
  ·
   exfalso
   push Not at D1
   obtain⟨⟨w_c,hwc⟩,⟨w_s,hws⟩⟩:=D1
   have mx:B w_c ⊆ Sᶜ := (S5 w_c).resolve_left hwc
   have kr:B w_s ⊆ S:=(S5 w_s).resolve_right hws
   have aU : ∀ B5 C3:W,B B5 ⊆ S → B C3 ⊆ Sᶜ → H.Adj B5 C3 → a ∈ B B5 ∧ b ∈ B C3:=by
    intro B5 C3 h1 h2 hadj12
    obtain⟨x,hx,y,hy,Wv⟩:=hadj B5 C3 hadj12
    obtain⟨rfl,rfl⟩:=y2 x y (h1 hx) (h2 hy) Wv
    exact⟨hx,hy⟩
   have Kc : ∃ wa wb:W,B wa ⊆ S ∧ B wb ⊆ Sᶜ ∧ H.Adj wa wb:=by
    have Nz : ∀ x y:W,H.Reachable x y:=by
     intro x y
     obtain⟨C0,_,_,hxu1,_⟩:=S2 x
     by_cases hy:y=C0
     · exact hy ▸ hxu1.reachable
     ·
      let xj:H.induce ({C0}ᶜ : Set W) →g H:=⟨Subtype.val,fun h=>h⟩
      exact Reachable.map xj ((h2conn C0).preconnected ⟨x,hxu1.ne⟩ ⟨y,hy⟩)
    obtain⟨wk⟩:=Nz w_s w_c
    have Dn : ∀ {p q:W},H.Walk p q → B p ⊆ S → B q ⊆ Sᶜ →
      ∃ wa wb:W,B wa ⊆ S ∧ B wb ⊆ Sᶜ ∧ H.Adj wa wb:=by
     intro p q wk'
     induction wk' with
     | @nil u=>intro h1 h2;obtain⟨x,hx⟩:=Ws u;exact (h2 hx (h1 hx)).elim
     | @cons u v _ Wz _ ih =>
      intro hu hq
      rcases S5 v with hvS | xy
      · exact ih hvS hq
      · exact⟨u,v,hu,xy,Wz⟩
    exact Dn wk kr mx
   obtain⟨wa,wb,hwaS,hwbC,hwab⟩:=Kc
   obtain⟨_,Bm⟩:=aU wa wb hwaS hwbC hwab
   by_cases l7 : ∃ u:W,u≠wb ∧ B u ⊆ Sᶜ
   ·
    obtain⟨u,hA,nd⟩:=l7
    have Bs:wa≠wb:=fun h=>by
     obtain⟨x,hx⟩:=Ws wa;exact (h ▸ hwbC) hx (hwaS hx)
    obtain⟨wk⟩:=(h2conn wb).preconnected ⟨wa,Bs⟩ ⟨u,hA⟩
    have Gm : ∀ {p q:({wb}ᶜ : Set W)},(H.induce ({wb}ᶜ : Set W)).Walk p q →
      B p.1 ⊆ S → B q.1 ⊆ S:=by
     intro p q wk'
     induction wk' with
     | @nil _ => exact id
     | @cons x y _ Wv _ ih =>
      intro hxS
      rcases S5 y.1 with hyS | vk
      · exact ih hyS
      · exact (Set.disjoint_left.mp (F1 y.1 wb y.2) (aU x.1 y.1 hxS vk Wv).2 Bm).elim
    obtain⟨x,hx⟩:=Ws u
    exact nd hx (Gm wk hwaS hx)
   ·
    push Not at l7
    obtain⟨C0,C6,hu12,h1,h2⟩:=S2 wb
    have jl:B C0 ⊆ S:=(S5 C0).resolve_right (l7 C0 h1.ne.symm)
    have jr:B C6 ⊆ S:=(S5 C6).resolve_right (l7 C6 h2.ne.symm)
    exact Set.disjoint_left.mp (F1 C0 C6 hu12)
     (aU C0 wb jl hwbC h1.symm).1 (aU C6 wb jr hwbC h2.symm).1
lemma Bz (w:Fin 5) : ∃ C0 C6:Fin 5,C0≠C6 ∧ K5.Adj w C0 ∧ K5.Adj w C6:=by
 fin_cases w <;> first
  | exact⟨1,2,by decide,by decide,by decide⟩
  | exact⟨0,2,by decide,by decide,by decide⟩
  | exact⟨0,1,by decide,by decide,by decide⟩
lemma Lw (B0:Fin 5):(K5.induce ({B0}ᶜ : Set (Fin 5))).Connected:=by
 let K7:Fin 5:=if B0=0 then 1 else 0
 have P9:K7≠B0:=by fin_cases B0 <;> decide
 have:Nonempty ({B0}ᶜ : Set (Fin 5)):=⟨⟨K7,P9⟩⟩
 have N5 : ∀ v:({B0}ᶜ : Set (Fin 5)),
   (K5.induce ({B0}ᶜ : Set (Fin 5))).Reachable ⟨K7,P9⟩ v:=fun v =>
  if hv:v.1=K7 then by rw[show v=⟨K7,P9⟩ from Subtype.ext hv]
  else Adj.reachable (show (K5.induce ({B0}ᶜ : Set (Fin 5))).Adj ⟨K7,P9⟩ v from Ne.symm hv)
 exact⟨fun a b=>(N5 a).symm.trans (N5 b)⟩
lemma yS (w:Fin 3 ⊕ Fin 3) :
  ∃ C0 C6:Fin 3 ⊕ Fin 3,C0≠C6 ∧ K33.Adj w C0 ∧ K33.Adj w C6:=by
 rcases w with _ | _
 · exact⟨Sum.inr 0,Sum.inr 1,by decide,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
 · exact⟨Sum.inl 0,Sum.inl 1,by decide,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩
lemma yJ (B0:Fin 3 ⊕ Fin 3) :
  (K33.induce ({B0}ᶜ : Set (Fin 3 ⊕ Fin 3))).Connected:=by
 rcases B0 with R8 | S8
 ·
  let D0:Fin 3:=if R8=0 then 1 else 0
  have Ao:(Sum.inl D0:Fin 3 ⊕ Fin 3)≠Sum.inl R8:=by fin_cases R8 <;> decide
  let Zc:({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3)):=⟨Sum.inl D0,Ao⟩
  let vo:({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3)):=⟨Sum.inr 0,by simp⟩
  have:Nonempty ({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3)):=⟨Zc⟩
  have mb:(K33.induce ({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj Zc vo:=Or.inl ⟨rfl,rfl⟩
  have N5 : ∀ v:({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3)),
    (K33.induce ({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Reachable Zc v:=by
   rintro⟨x | y,hv⟩
   ·
    exact mb.reachable.trans (Adj.reachable
     (show (K33.induce ({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj vo ⟨Sum.inl x,hv⟩ from Or.inr ⟨rfl,rfl⟩))
   ·
    exact Adj.reachable
     (show (K33.induce ({Sum.inl R8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj Zc ⟨Sum.inr y,hv⟩ from Or.inl ⟨rfl,rfl⟩)
  exact⟨fun a b=>(N5 a).symm.trans (N5 b)⟩
 ·
  let E7:Fin 3:=if S8=0 then 1 else 0
  have Sf:(Sum.inr E7:Fin 3 ⊕ Fin 3)≠Sum.inr S8:=by fin_cases S8 <;> decide
  let Zc:({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3)):=⟨Sum.inr E7,Sf⟩
  let vo:({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3)):=⟨Sum.inl 0,by simp⟩
  have:Nonempty ({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3)):=⟨Zc⟩
  have mb:(K33.induce ({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj Zc vo:=Or.inr ⟨rfl,rfl⟩
  have N5 : ∀ v:({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3)),
    (K33.induce ({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Reachable Zc v:=by
   rintro⟨x | y,hv⟩
   ·
    exact Adj.reachable
     (show (K33.induce ({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj Zc ⟨Sum.inl x,hv⟩ from Or.inr ⟨rfl,rfl⟩)
   ·
    exact mb.reachable.trans (Adj.reachable
     (show (K33.induce ({Sum.inr S8}ᶜ : Set (Fin 3 ⊕ Fin 3))).Adj vo ⟨Sum.inr y,hv⟩ from Or.inl ⟨rfl,rfl⟩))
  exact⟨fun a b=>(N5 a).symm.trans (N5 b)⟩
private def j6 {V:Type} [Fintype V] (G:SimpleGraph V):Finset (V × V) :=
 Finset.univ.filter fun p:V × V=>p.1≠p.2 ∧ ¬ G.Adj p.1 p.2
lemma qfg {V:Type} [Fintype V] [Nonempty V] (G:SimpleGraph V)
  (hwf:zz G) :
  ∃ G' : SimpleGraph V,G ≤ G' ∧ G'.Connected ∧ zz G' := by
 generalize hk:(j6 G).card=k
 induction k using Nat.strong_induction_on generalizing G with
 | h k ih =>
  by_cases B2:G.Connected
  · exact⟨G,le_rfl,B2,hwf⟩
  ·
   obtain⟨F7⟩ := ‹Nonempty V›
   let S:Set V:={ x:V | G.Reachable F7 x }
   have dZ:F7 ∈ S := .rfl
   have t6 : ∃ G9:V,G9 ∉ S:=by
    by_contra Wx;push Not at Wx
    exact B2 ⟨fun x y=>(Wx x).symm.trans (Wx y)⟩
   obtain⟨G9,cR⟩:=t6
   have Yw : ∀ x ∈ S,∀ y ∉ S,¬ G.Adj x y:=fun x hx y hy Wv=>hy (hx.trans Wv.reachable)
   have Wu:F7≠G9:=fun h=>cR (h ▸ dZ)
   let W4:=G ⊔ zv F7 G9
   have Ji:zz W4 :=
    ⟨fun h=>hwf.1 (rS Bz Lw S Yw dZ cR h),
    fun h=>hwf.2 (rS yS yJ S Yw dZ cR h)⟩
   have wZ:G ≤ W4:=le_sup_left
   have N9:W4.Adj F7 G9:=Or.inr ((qz Wu).mpr (Or.inl ⟨rfl,rfl⟩))
   have Dh:j6 W4 ⊂ j6 G:=by
    rw[Finset.ssubset_iff_of_subset]
    · exact⟨(F7,G9),by simp[j6,Wu,Yw F7 dZ G9 cR],by simp[j6,N9]⟩
    ·
     intro p hp
     simp only[j6,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
     exact⟨hp.1,fun h=>hp.2 (wZ h)⟩
   obtain⟨G',ww,J2,hwf'⟩:=ih _ (hk ▸ Finset.card_lt_card Dh) W4 Ji rfl
   exact⟨G',wZ.trans ww,J2,hwf'⟩
end
end A6
namespace A1
namespace PermCycles
noncomputable section
open scoped Classical
private lemma fG {D:Type} (π : Equiv.Perm D) (a b x:D) (k : ℕ)
  (havoid : ∀ j,j < k → (π ^ j) x≠a ∧ (π ^ j) x≠b) :
  ((π * Equiv.swap a b) ^ k) x=(π ^ k) x:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  have hk:((π * Equiv.swap a b) ^ k) x=(π ^ k) x :=
   ih (fun j hj=>havoid j (Nat.lt_succ_of_lt hj))
  rw[pow_succ',m9,hk,m9,
   m7 (havoid k (Nat.lt_succ_self k)).1
    (havoid k (Nat.lt_succ_self k)).2,
   ← m9,← pow_succ']
lemma z1 {D:Type} [Fintype D] (π : Equiv.Perm D)
  {a b:D} (Xx : ¬ π.SameCycle a b) (x y:D) :
  (π * Equiv.swap a b).SameCycle x y ↔
   π.SameCycle x y ∨
   ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)):=by
 let π' := π * Equiv.swap a b
 have n7 : ∀ k : ℕ,(π ^ k) b≠a:=fun k hk=>Xx ⟨-(k : ℤ),by
  rw[← hk,← m9,← zpow_natCast,← zpow_add];simp⟩
 have x6 : ∀ k : ℕ,(π ^ k) a≠b:=fun k hk=>Xx ⟨k,by simpa using hk⟩
 obtain⟨kb,hkb0,hkb,t8⟩:=zk π (Equiv.Perm.SameCycle.refl π b)
 obtain⟨ka,hka0,hka,n0⟩:=zk π (Equiv.Perm.SameCycle.refl π a)
 have Z5 : ∀ j,j < kb → (π' ^ (j+1)) a=(π ^ (j+1)) b:=by
  intro j hj
  rw[pow_succ,m9]
  have h1 : π' a = π b:=by simp[π']
  rw[h1,pow_succ,m9]
  apply fG
  intro r hr
  refine⟨?_,?_⟩
  · rw[← m9,← pow_succ];exact n7 (r+1)
  · rw[← m9,← pow_succ];exact (t8 (r+1) (by omega) (by omega)).1
 have v2:(π' ^ kb) a=b:=by
  have:=Z5 (kb - 1) (by omega)
  rw[show kb - 1+1=kb by omega] at this
  exact this.trans hkb
 have r9 : ∀ j,j < ka → (π' ^ (j+1)) b=(π ^ (j+1)) a:=by
  intro j hj
  rw[pow_succ,m9]
  have h1 : π' b = π a:=by simp[π']
  rw[h1,pow_succ,m9]
  apply fG
  intro r hr
  refine⟨?_,?_⟩
  · rw[← m9,← pow_succ];exact (n0 (r+1) (by omega) (by omega)).1
  · rw[← m9,← pow_succ];exact x6 (r+1)
 have Z2 : π'.SameCycle a b:=(qb π' a b).mpr ⟨kb,v2⟩
 have M5 : ∀ u,π.SameCycle a u → π'.SameCycle a u:=by
  intro u hu
  obtain⟨k,_,hk⟩:=q2 π hu
  have Wy:(π ^ (k % ka)) a=u:=by
   rw[← hk]
   have Xc : ∀ q : ℕ,(π ^ (ka * q)) a=a:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hka,ih]
   conv_rhs=>rw[← Nat.div_add_mod k ka,add_comm,pow_add,m9,Xc]
  by_cases hm:k % ka=0
  ·
   have F8:u=a:=by simpa[hm] using Wy.symm
   rw[F8]
  ·
   have Xh:k % ka < ka:=Nat.mod_lt k hka0
   have zs:=r9 (k % ka - 1) (by omega)
   rw[show k % ka - 1+1=k % ka by omega,Wy] at zs
   exact Z2.trans ((qb π' b u).mpr ⟨k % ka,zs⟩)
 have L8 : ∀ u,π.SameCycle b u → π'.SameCycle a u:=by
  intro u hu
  obtain⟨k,_,hk⟩:=q2 π hu
  have Wy:(π ^ (k % kb)) b=u:=by
   rw[← hk]
   have Xc : ∀ q : ℕ,(π ^ (kb * q)) b=b:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,hkb,ih]
   conv_rhs=>rw[← Nat.div_add_mod k kb,add_comm,pow_add,m9,Xc]
  by_cases hm:k % kb=0
  ·
   have:u=b:=by simpa[hm] using Wy.symm
   subst this;exact Z2
  ·
   have Xh:k % kb < kb:=Nat.mod_lt k hkb0
   have zs:=Z5 (k % kb - 1) (by omega)
   rw[show k % kb - 1+1=k % kb by omega,Wy] at zs
   exact (qb π' a u).mpr ⟨k % kb,zs⟩
 have S3 : ∀ u,¬ π.SameCycle a u → ¬ π.SameCycle b u →
   ∀ k : ℕ,(π' ^ k) u=(π ^ k) u:=by
  intro u hua hub k
  apply fG
  intro j _
  constructor
  ·
   intro Wq;exact hua ⟨-(j : ℤ),by
    rw[← Wq,← m9,← zpow_natCast,← zpow_add];simp⟩
  ·
   intro Wq;exact hub ⟨-(j : ℤ),by
    rw[← Wq,← m9,← zpow_natCast,← zpow_add];simp⟩
 constructor
 ·
  intro Wv
  by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
  ·
   by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
   · exact Or.inr ⟨hx,hy⟩
   ·
    push Not at hy
    obtain⟨k,hk⟩:=(qb π' y x).mp Wv.symm
    rw[S3 y hy.1 hy.2 k] at hk
    have Yq : π.SameCycle y x:=(qb π y x).mpr ⟨k,hk⟩
    rcases hx with Ye | Xv
    · exact (hy.1 (Ye.trans Yq.symm)).elim
    · exact (hy.2 (Xv.trans Yq.symm)).elim
  ·
   push Not at hx
   obtain⟨k,hk⟩:=(qb π' x y).mp Wv
   rw[S3 x hx.1 hx.2 k] at hk
   exact Or.inl ((qb π x y).mpr ⟨k,hk⟩)
 ·
  rintro (Wv | ⟨hx,hy⟩)
  ·
   by_cases Ye : π.SameCycle a x
   · exact (M5 x Ye).symm.trans (M5 y (Ye.trans Wv))
   ·
    by_cases Xv : π.SameCycle b x
    · exact (L8 x Xv).symm.trans (L8 y (Xv.trans Wv))
    ·
     obtain⟨k,hk⟩:=(qb π x y).mp Wv
     exact (qb π' x y).mpr ⟨k,(S3 x Ye Xv k).trans hk⟩
  · exact (hx.elim (M5 x) (L8 x)).symm.trans (hy.elim (M5 y) (L8 y))
lemma mH {A7 A8:Type} (C2:Equiv.Perm A7) (D4:Equiv.Perm A8)
  (n : ℕ) (x:A7) :
  ((Equiv.Perm.sumCongr C2 D4) ^ n) (Sum.inl x)=Sum.inl ((C2 ^ n) x):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[pow_succ',m9,ih,Equiv.Perm.sumCongr_apply,Sum.map_inl,← m9,← pow_succ']
lemma rG {A7 A8:Type} (C2:Equiv.Perm A7) (D4:Equiv.Perm A8)
  (n : ℕ) (y:A8) :
  ((Equiv.Perm.sumCongr C2 D4) ^ n) (Sum.inr y)=Sum.inr ((D4 ^ n) y):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[pow_succ',m9,ih,Equiv.Perm.sumCongr_apply,Sum.map_inr,← m9,← pow_succ']
lemma za {A7 A8:Type} [Fintype A7] [Fintype A8]
  (C2:Equiv.Perm A7) (D4:Equiv.Perm A8) (a b:A7) :
  (Equiv.Perm.sumCongr C2 D4).SameCycle (Sum.inl a) (Sum.inl b) ↔ C2.SameCycle a b:=by
 rw[qb,qb]
 constructor
 · rintro⟨k,hk⟩;rw[mH] at hk;exact⟨k,Sum.inl.inj hk⟩
 · rintro⟨k,hk⟩;exact⟨k,by rw[mH,hk]⟩
lemma q7 {A7 A8:Type} [Fintype A7] [Fintype A8]
  (C2:Equiv.Perm A7) (D4:Equiv.Perm A8) (a b:A8) :
  (Equiv.Perm.sumCongr C2 D4).SameCycle (Sum.inr a) (Sum.inr b) ↔ D4.SameCycle a b:=by
 rw[qb,qb]
 constructor
 · rintro⟨k,hk⟩;rw[rG] at hk;exact⟨k,Sum.inr.inj hk⟩
 · rintro⟨k,hk⟩;exact⟨k,by rw[rG,hk]⟩
lemma qf {A7 A8:Type} [Fintype A7] [Fintype A8]
  (C2:Equiv.Perm A7) (D4:Equiv.Perm A8) (a:A7) (b:A8) :
  ¬ (Equiv.Perm.sumCongr C2 D4).SameCycle (Sum.inl a) (Sum.inr b):=by
 rw[qb]
 rintro⟨k,hk⟩
 rw[mH] at hk
 exact Sum.inl_ne_inr hk
lemma eK {A7 A8:Type} [Fintype A7] [Fintype A8]
  (C2:Equiv.Perm A7) (D4:Equiv.Perm A8) :
  qp (Equiv.Perm.sumCongr C2 D4)=qp C2+qp D4:=by
 let π := Equiv.Perm.sumCongr C2 D4
 let f:zr C2 ⊕ zr D4 → zr π := fun s =>
  match s with
  | Sum.inl R2=>Quotient.liftOn R2 (fun x=>zb π (Sum.inl x))
    (fun a b Wu=>(qa π _ _).mpr ((za C2 D4 a b).mpr Wu))
  | Sum.inr X4=>Quotient.liftOn X4 (fun y=>zb π (Sum.inr y))
    (fun a b Wu=>(qa π _ _).mpr ((q7 C2 D4 a b).mpr Wu))
 have hf:Function.Bijective f:=by
  constructor
  ·
   rintro (R2 | X4) (sN | tA) h
   ·
    induction R2 using Quotient.ind with | _ a =>
    induction sN using Quotient.ind with | _ b =>
    exact congrArg Sum.inl ((qa C2 a b).mpr
     ((za C2 D4 a b).mp ((qa π _ _).mp h)))
   ·
    induction R2 using Quotient.ind with | _ a =>
    induction tA using Quotient.ind with | _ b =>
    exact (qf C2 D4 a b ((qa π _ _).mp h)).elim
   ·
    induction X4 using Quotient.ind with | _ a =>
    induction sN using Quotient.ind with | _ b =>
    exact (qf C2 D4 b a ((qa π _ _).mp h).symm).elim
   ·
    induction X4 using Quotient.ind with | _ a =>
    induction tA using Quotient.ind with | _ b =>
    exact congrArg Sum.inr ((qa D4 a b).mpr
     ((q7 C2 D4 a b).mp ((qa π _ _).mp h)))
  ·
   intro o
   induction o using Quotient.ind with
   | _ s =>
    rcases s with x | y
    · exact⟨Sum.inl (zb C2 x),rfl⟩
    · exact⟨Sum.inr (zb D4 y),rfl⟩
 rw[qd,qd,qd,← Fintype.card_sum]
 exact (Fintype.card_of_bijective hf).symm
end
end PermCycles
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
lemma Ly {D:Type} [Fintype D] (M:DartMap D)
  (d:D) (Xb:M.qj) (zl:M.zf) (Ym:3 ≤ M.V)
  (wB:(M.graph \ A6.zv (M.src d) (M.dst d)).Connected) :
  (M.qw d).qj ∧ (M.qw d).zf ∧
  ∃ (ι : (M.qw d).Vert ≃ M.Vert),
   (∀ x:{x:D // x≠d ∧ x≠M.α d},ι ((M.qw d).src x)=M.src x.1) ∧
   (∀ u v:(M.qw d).Vert,(M.qw d).graph.Adj u v ↔
    (M.graph.Adj (ι u) (ι v) ∧ s(ι u,ι v)≠s(M.src d,M.dst d))):=by
 have hE:=M.dY d
 let yR:=M.graph \ A6.zv (M.src d) (M.dst d)
 have T7 : ∀ u:M.Vert,∃ x:{x:D // x≠d ∧ x≠M.α d},M.src x.1=u:=by
  intro u
  have jH : ∃ v:M.Vert,v≠u:=by
   by_contra Wx;push Not at Wx
   have yn:M.V ≤ 1:=by
    rw[V,qd]
    have:=Fintype.card_le_of_injective
     (fun v:M.Vert=>(⟨v,Wx v⟩:({u}:Set M.Vert)))
     (fun a b h=>congrArg Subtype.val h)
    simpa using this
   omega
  obtain⟨v,hv⟩:=jH
  obtain⟨wk⟩:=wB.preconnected u v
  cases wk with
  | nil=>exact (hv rfl).elim
  | @cons _ w _ hadj _ =>
   rw[SimpleGraph.sdiff_adj] at hadj
   obtain⟨⟨_,x,Zo,hxt⟩,hnotE⟩:=hadj
   have Yf:x≠d:=by
    rintro rfl
    apply hnotE
    exact (A6.qz (zl.1 x)).mpr (Or.inl ⟨Zo.symm,hxt.symm⟩)
   have hxα : x≠M.α d:=by
    rintro rfl
    apply hnotE
    have Zl:M.src (M.α d)=M.dst d:=rfl
    have Zz:M.dst (M.α d)=M.src d:=by simp[dst,M.α_sq]
    exact (A6.qz (zl.1 d)).mpr
     (Or.inr ⟨Zo.symm.trans Zl,hxt.symm.trans Zz⟩)
   exact⟨⟨x,Yf,hxα⟩,Zo⟩
 let f:(M.qw d).Vert → M.Vert:=fun u =>
  Quotient.liftOn u (fun x=>M.src x.1) (fun a b Wu =>
   (qa M.σ a.1 b.1).mpr ((M.dJ d a b).mp Wu))
 have W5:Function.Bijective f :=
  ⟨fun u v h=>by
   induction u using Quotient.ind with | _ a =>
   induction v using Quotient.ind with | _ b =>
   exact (qa _ a b).mpr
    ((M.dJ d a b).mpr ((qa M.σ a.1 b.1).mp h)),
  fun u=>let ⟨x,hx⟩:=T7 u;⟨(M.qw d).src x,hx⟩⟩
 let ι : (M.qw d).Vert ≃ M.Vert:=Equiv.ofBijective f W5
 have u1 : ∀ x:{x:D // x≠d ∧ x≠M.α d},ι ((M.qw d).src x)=M.src x.1 :=
  fun _ => rfl
 have W1 : ∀ u v:(M.qw d).Vert,(M.qw d).graph.Adj u v ↔
   (M.graph.Adj (ι u) (ι v) ∧ s(ι u,ι v)≠s(M.src d,M.dst d)):=by
  intro u v
  constructor
  ·
   rintro⟨Ws,x,rfl,rfl⟩
   refine⟨⟨fun h=>Ws (ι.injective h),x.1,rfl,rfl⟩,?_⟩
   intro hs
   rcases Sym2.eq_iff.mp hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact x.2.1 (zl.2 x.1 d h1 h2)
   ·
    exact x.2.2 (zl.2 x.1 (M.α d) h1 (by
     change M.dst x.1=M.src (M.α (M.α d))
     rw[M.α_sq];exact h2))
  ·
   rintro⟨⟨Ws,x,h1,h2⟩,dT⟩
   have hx:x≠d ∧ x≠M.α d:=by
    constructor
    · rintro rfl;exact dT (by rw[← h1,← h2])
    ·
     rintro rfl
     have wx : M.src d = ι v:=by simpa[dst,M.α_sq] using h2
     exact dT (by rw[← h1,← wx];exact Sym2.eq_swap)
   exact⟨fun h=>Ws (congrArg ι h),⟨x,hx⟩,
    ι.injective (by change M.src x = ι u;exact h1),
    ι.injective (by change M.src (M.α x) = ι v;exact h2)⟩
 have P1:(M.qw d).zf:=by
  constructor
  ·
   intro x h
   exact zl.1 x.1 (congrArg ι h)
  ·
   intro x y hs ht
   apply Subtype.ext
   exact zl.2 x.1 y.1 (congrArg ι hs) (congrArg ι ht)
 have J2:(M.qw d).z4:=by
  obtain⟨qk⟩:=Xb.1.1
  obtain⟨Tm,_⟩:=T7 (M.src qk)
  let Yp:(M.qw d).graph ≃g yR :=
   ⟨ι,fun {a b}=>by
    rw[SimpleGraph.sdiff_adj,A6.qz (zl.1 d),W1,ne_eq,Sym2.eq_iff]⟩
  exact⟨⟨Tm⟩,Yp.connected_iff.mpr wB⟩
 have aS:(M.qw d).V=M.V:=by
  dsimp only[V];rw[qd,qd];exact Fintype.card_congr ι
 have Zf:=(M.qw d).qL J2
 let H8:=M.φ * Equiv.swap d (M.α d)
 have fH:M.σ d≠d:=fun h=>by
  obtain⟨⟨x,Yf,_⟩,hx⟩:=T7 (M.src d)
  exact Yf (zg M.σ h ((qa M.σ d x).mp hx.symm))
 have gF:M.σ (M.α d)≠M.α d:=fun h=>by
  obtain⟨⟨x,_,hxαd⟩,hx⟩:=T7 (M.dst d)
  exact hxαd (zg M.σ h ((qa M.σ (M.α d) x).mp hx.symm))
 have w7:H8 d≠d:=by simpa[H8,φ,M.α_sq] using fH
 have w2:q9 H8 d ⟨M.α d,M.α_ne d⟩≠⟨M.α d,M.α_ne d⟩:=by
  intro h
  have Xd:=congrArg Subtype.val h
  rw[X7] at Xd
  split_ifs at Xd with hif
  ·
   have h1:M.σ (M.α d)=d:=by simpa[H8,φ] using hif
   exact (zl.1 d ((M.src_σ (M.α d)).symm.trans (congrArg M.src h1)).symm).elim
  · exact gF (by simpa[H8,φ] using Xd)
 have s9:(M.qw d).F=qp H8:=by
  change qp (M.qw d).φ = qp H8
  rw[M.aH d]
  exact aV H8 d (M.α d) (M.α_ne d) w7 w2
 have uX:(M.qw d).F+1=M.F:=by
  have fV:=Xb.2
  dsimp only[H8] at s9
  dsimp only[F] at s9 fV Zf ⊢
  by_cases D1:M.φ.SameCycle d (M.α d)
  ·
   have Yc:=zi M.φ (M.α_ne d).symm D1
   omega
  ·
   have kz:=qx M.φ D1
   omega
 exact⟨⟨J2,by have:=Xb.2;omega⟩,P1,ι,u1,W1⟩
lemma pD {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (Ym:3 ≤ M.V)
  (qe:D) (S2:M.σ qe≠qe) :
  ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
   M'.qj ∧ M'.zf ∧
   ∃ (ι : M.Vert ↪ M'.Vert) (x' : M'.Vert),
    (∀ u:M.Vert,ι u≠x') ∧
    (∀ v:M'.Vert,v=x' ∨ ∃ u:M.Vert,v = ι u) ∧
    (∀ u v:M.Vert,M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u v) ∧
    (∀ u:M.Vert,M'.graph.Adj x' (ι u) ↔
     u=M.src qe ∨ u=M.dst qe ∨ u=M.dst (M.σ⁻¹ qe)):=by
 let z:=M.src qe
 let B5:=M.dst qe
 let L3:=M.σ⁻¹ qe
 let s0:=M.dst L3
 have vU:M.src L3=z:=by
  have h:=M.src_σ L3
  have h2:M.σ L3=qe:=by simp[L3]
  rw[h2] at h
  exact h.symm
 have Pu:L3≠qe:=fun h=>S2 (by
  have h2:M.σ L3=qe:=by simp[L3]
  rwa[h] at h2)
 have lN:s0≠B5:=fun h=>Pu (zl.2 L3 qe vU h)
 have Ff:B5≠z:=(zl.1 qe).symm
 have Lj:s0≠z:=fun h=>zl.1 L3 (vU.trans h.symm)
 let L:=M.qr (M.face qe)
 have ng:3 ≤ L:=M.v9 Xb.1 zl Ym (M.face qe)
 have zX:(M.φ ^ (L - 1)) qe=M.α L3:=by
  apply M.φ.injective
  rw[← m9,← pow_succ',show L - 1+1=L by omega,
   (M.q5 qe).1]
  change qe=M.σ (M.α (M.α L3))
  rw[M.α_sq]
  simp[L3]
 obtain⟨D7,H0,C9,c3,M9,S0,aP,d5,_,kD,_,_,mL⟩ :=
  M.cW qe Xb zl
 let qh:=M.q0 qe
 have zS : ∀ u v:M.Vert,qh.graph.Adj (C9 u) (C9 v) ↔ M.graph.Adj u v:=by
  intro u v
  refine⟨?_,aP u v⟩
  rintro⟨Ws,o,ho1,ho2⟩
  rcases o with _ | (_ | c)
  · exact (S0 u ho1.symm).elim
  · exact (S0 v ho2.symm).elim
  ·
   exact⟨fun h=>Ws (congrArg C9 h),c,
    C9.injective ((M9 c).trans ho1),
    C9.injective ((M9 (M.α c)).trans ho2)⟩
 have cS : ∀ v:qh.Vert,v=qh.src none ∨ ∃ u:M.Vert,v=C9 u:=by
  intro v;induction v using Quotient.ind with
  | _ o =>
   change qh.src o=qh.src none ∨ ∃ u:M.Vert,qh.src o=C9 u
   rcases o with _ | (_ | c)
   · exact Or.inl rfl
   ·
    right;refine⟨z,?_⟩
    rw[M9 qe]
    exact (qa qh.σ _ _).mpr
     ((eB _ _ _).mpr (q1 M.σ qe))
   · exact Or.inr ⟨M.src c,(M9 c).symm⟩
 have gA:qh.qr (qh.face none)=L+2:=by rw[kD,mL]
 let F2:=(qh.φ ^ 2) none
 have nS:F2=some (some (M.φ qe)):=M.v8 qe 1 (by omega)
 have u3:qh.src F2=C9 B5:=by
  rw[nS,← M9 (M.φ qe),M.src_φ]
 have Nc:qh.face none=qh.face F2:=(q6 qh.φ 2 none).symm
 have Wt:(none:Option (Option D))≠F2:=by rw[nS];simp
 have p7:qh.src none≠qh.src F2:=by rw[u3];exact (S0 B5).symm
 have mD : ¬ qh.graph.Adj (qh.src none) (qh.src F2):=by
  rw[u3,d5];exact Ff
 obtain⟨E6,H7,D3,cG,Ku,_,x8,_,_,zQ,Gg,_⟩ :=
  qh.z0 none F2 D7 H0 Nc Wt p7 mD
   (k₁ := 2) (by omega) (by rw[gA];omega) rfl
 let qi:=qh.qg none F2
 let F4:=(qi.φ ^ (L - 1)) (some none)
 have pW:F4=some (some (some (some (M.α L3)))):=by
  have Xz:=Gg (L - 2) (by rw[gA];omega)
  rw[show L - 2+1=L - 1 by omega,show 2+(L - 2)=L by omega] at Xz
  have nD:=M.v8 qe (L - 1) (by omega)
  rw[show L - 1+1=L by omega,zX] at nD
  exact Xz.trans (congrArg (some ∘ some) nD)
 have bY:qi.src F4=D3 (C9 s0):=by
  rw[pW,← cG,← M9 (M.α L3)];rfl
 have xV:qi.face (some none)=qi.face F4:=(q6 qi.φ (L - 1) (some none)).symm
 have Ww:(some none:Option (Option (Option (Option D))))≠F4:=by rw[pW];simp
 have g0:qi.src (some none)=D3 (qh.src none):=Ku.symm
 have aB:qi.src (some none)≠qi.src F4:=by
  rw[g0,bY]
  exact fun h=>S0 s0 (D3.injective h).symm
 have gV : ¬ qi.graph.Adj (qi.src (some none)) (qi.src F4):=by
  rw[g0,bY,x8]
  rintro (h1 | ⟨_,h2⟩ | ⟨h2,_⟩)
  · exact Lj ((d5 s0).mp h1)
  · exact lN (C9.injective (h2.trans u3))
  · exact p7 h2
 obtain⟨U8,Y3,N6,_,Ua,_,vL,_,_,_,_,_⟩ :=
  qi.z0 (some none) F4 E6 H7 xV Ww aB gV
   (k₁ := L - 1) (by omega) (by rw[zQ,gA];omega) rfl
 let B1:=qi.qg (some none) F4
 let ι : M.Vert ↪ B1.Vert:=C9.trans (D3.toEmbedding.trans N6.toEmbedding)
 let x' : B1.Vert:=N6 (D3 (qh.src none))
 refine⟨_,inferInstance,B1,U8,Y3,ι,x',?_,?_,?_,?_⟩
 ·
  intro u h
  exact S0 u (D3.injective (N6.injective h))
 ·
  intro v
  obtain⟨E1,rfl⟩:=N6.surjective v
  obtain⟨D6,rfl⟩:=D3.surjective E1
  rcases cS D6 with rfl | ⟨u,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u,rfl⟩
 ·
  intro u v
  change B1.graph.Adj (N6 (D3 (C9 u))) (N6 (D3 (C9 v))) ↔ M.graph.Adj u v
  rw[vL,x8,zS]
  constructor
  ·
   rintro ((h | ⟨h1,_⟩ | ⟨_,h1⟩) | ⟨h1,_⟩ | ⟨_,h1⟩)
   · exact h
   · exact (S0 u h1).elim
   · exact (S0 v h1).elim
   · exact (S0 u (D3.injective (h1.trans g0))).elim
   · exact (S0 v (D3.injective (h1.trans g0))).elim
  · exact fun h=>Or.inl (Or.inl h)
 ·
  intro u
  change B1.graph.Adj (N6 (D3 (qh.src none))) (N6 (D3 (C9 u))) ↔ _
  rw[vL,x8,d5]
  constructor
  ·
   rintro ((h | ⟨_,h2⟩ | ⟨h2,_⟩) | ⟨_,h2⟩ | ⟨h2,_⟩)
   · exact Or.inl h
   · exact Or.inr (Or.inl (C9.injective (h2.trans u3)))
   · exact (p7 h2).elim
   · exact Or.inr (Or.inr (C9.injective (D3.injective (h2.trans bY))))
   · exact (aB (g0.trans h2)).elim
  ·
   rintro (rfl | rfl | rfl)
   · exact Or.inl (Or.inl rfl)
   · exact Or.inl (Or.inr (Or.inl ⟨rfl,u3.symm⟩))
   · exact Or.inr (Or.inl ⟨g0.symm,bY.symm⟩)
end
end DartMap
end A1
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
def qm:DartMap (Fin 2) where
 α := Equiv.swap 0 1
 σ := 1
 α_sq x:=by fin_cases x <;> decide
 α_ne x:=by fin_cases x <;> decide
lemma pE :
  qm.qj ∧ qm.zf ∧
  qm.src 0≠qm.src 1 ∧
  ∀ u v:qm.Vert,qm.graph.Adj u v ↔ u≠v:=by
 have Yv:qm.src 0≠qm.src 1:=by
  intro h
  have Yo:=(qa qm.σ 0 1).mp h
  have:=zg qm.σ (d:=0) (x:=1) rfl Yo
  omega
 have J3 : ∀ u:qm.Vert,u=qm.src 0 ∨ u=qm.src 1:=by
  intro u;induction u using Quotient.ind with
  | _ x =>
   change qm.src x=qm.src 0 ∨ qm.src x=qm.src 1
   fin_cases x
   · exact Or.inl rfl
   · exact Or.inr rfl
 have wT:qm.graph.Adj (qm.src 0) (qm.src 1) :=
  ⟨Yv,0,rfl,rfl⟩
 have pJ : ∀ u v:qm.Vert,qm.graph.Adj u v ↔ u≠v:=by
  intro u v
  refine⟨fun h=>h.1,fun Ws => ?_⟩
  rcases J3 u with rfl | rfl <;> rcases J3 v with rfl | rfl
  · exact (Ws rfl).elim
  · exact wT
  · exact wT.symm
  · exact (Ws rfl).elim
 have B2:qm.z4:=by
  have:Nonempty qm.Vert:=⟨qm.src 0⟩
  refine⟨⟨0⟩,⟨fun u v => ?_⟩⟩
  by_cases Wz:u=v
  · rw[Wz]
  · exact ((pJ u v).mpr Wz).reachable
 have hV:qm.V=2:=by
  rw[DartMap.V,qd]
  let f:Fin 2 → qm.Vert:=fun i=>qm.src i
  have hf:Function.Bijective f:=by
   refine⟨fun a b h => ?_,fun u => ?_⟩
   ·
    fin_cases a <;> fin_cases b
    · rfl
    · exact (Yv h).elim
    · exact (Yv h.symm).elim
    · rfl
   ·
    rcases J3 u with rfl | rfl
    · exact⟨0,rfl⟩
    · exact⟨1,rfl⟩
  exact (Fintype.card_of_bijective hf).symm
 have hF:qm.F=1:=by
  rw[DartMap.F,qd]
  have hφ0:qm.φ 0=1:=rfl
  have Wx : ∀ f:qm.Face,f=qm.face 0:=by
   intro f;induction f using Quotient.ind with
   | _ x =>
    change qm.face x=qm.face 0
    fin_cases x
    · rfl
    ·
     change qm.face 1=qm.face 0
     rw[← hφ0];exact qm.face_φ 0
  have Yi:Fintype.card qm.Face ≤ 1:=by
   have:=Fintype.card_le_of_injective
    (fun f:qm.Face=>(⟨f,Wx f⟩:({qm.face 0}:Set qm.Face)))
    (fun a b h=>congrArg Subtype.val h)
   simpa using this
  have Xr:1 ≤ Fintype.card qm.Face:=Fintype.card_pos_iff.mpr ⟨qm.face 0⟩
  dsimp only[DartMap.Face] at Yi Xr ⊢
  omega
 have hE:qm.E=1:=by
  have:=qm.H6
  have hc:Fintype.card (Fin 2)=2:=rfl
  omega
 have zl:qm.zf:=by
  refine⟨fun x => ?_,fun x y hs _ => ?_⟩
  ·
   fin_cases x
   · exact Yv
   · exact Yv.symm
  ·
   fin_cases x <;> fin_cases y
   · rfl
   · exact (Yv hs).elim
   · exact (Yv hs.symm).elim
   · rfl
 exact⟨⟨B2,by omega⟩,zl,Yv,pJ⟩
lemma Gd {V:Type} [Fintype V] (G:SimpleGraph V)
  (E5:Fintype.card V=2) (B2:G.Connected) :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 obtain⟨Xb,_,Yv,Eg⟩:=pE
 let ef:V ≃ Fin 2:=Fintype.equivOfCardEq E5
 have Yn:Function.Bijective (fun i:Fin 2=>qm.src i):=by
  refine⟨fun a b h => ?_,fun u => ?_⟩
  ·
   fin_cases a <;> fin_cases b
   · rfl
   · exact (Yv h).elim
   · exact (Yv h.symm).elim
   · rfl
  ·
   induction u using Quotient.ind with
   | _ x=>exact⟨x,rfl⟩
 let e:V ≃ qm.Vert:=ef.trans (Equiv.ofBijective _ Yn)
 refine⟨Fin 2,inferInstance,qm,Xb,e,fun u v => ?_⟩
 rw[Eg,e.injective.ne_iff]
 refine⟨fun h=>h.ne,fun Ws => ?_⟩
 obtain⟨wk⟩:=B2.preconnected u v
 cases wk with
 | nil=>exact (Ws rfl).elim
 | @cons _ w _ hadj rest =>
  by_cases hvw:w=v
  · exact hvw ▸ hadj
  ·
   exfalso
   have h3:({u,v,w}:Finset V).card=3:=by
    rw[m8,m8,Finset.card_singleton]
    · simp[Ne.symm hvw]
    · simp[Ws,hadj.ne]
   have:=Finset.card_le_univ ({u,v,w}:Finset V)
   omega
lemma uR :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ M.zf ∧ M.V=3 ∧
   (∀ u v:M.Vert,M.graph.Adj u v ↔ u≠v):=by
 obtain⟨n8,Jm,Yv,tR⟩:=pE
 obtain⟨D7,H0,C9,c3,M9,S0,aP,d5,_,kD,_,_,mL⟩ :=
  qm.cW 0 n8 Jm
 let qh:=qm.q0 0
 have nz:qm.qr (qm.face 0)=2:=by
  have Yi:qm.qr (qm.face 0) ≤ Fintype.card (Fin 2) :=
   Finset.card_le_univ _
  have Xr:=qm.u2 (qm.face 0)
  have Wt:qm.qr (qm.face 0)≠1:=by
   intro h1
   have hp:=(qm.q5 0).1
   rw[h1,pow_one] at hp
   exact absurd hp (by decide)
  have xc:Fintype.card (Fin 2)=2:=rfl
  omega
 have jt:qh.qr (qh.face none)=4:=by rw[kD,mL,nz]
 let t:=(qh.φ ^ 2) none
 have xA:t=some (some 1):=by
  have:=qm.v8 0 1 (by omega)
  exact this
 have eG:qh.src t=C9 (qm.src 1):=by rw[xA];exact (M9 1).symm
 have N2:qh.src none≠qh.src t:=by rw[eG];exact (S0 _).symm
 have a0 : ¬ qh.graph.Adj (qh.src none) (qh.src t):=by
  rw[eG,d5];exact Yv.symm
 obtain⟨E6,H7,D3,_,_,_,x8,_,_,_,_,_⟩ :=
  qh.z0 none t D7 H0 (q6 qh.φ 2 none).symm
   (by rw[xA];simp) N2 a0 (k₁ := 2) (by omega) (by rw[jt];omega) rfl
 let qi:=qh.qg none t
 have uw:qi.V=3:=by
  have pt:qm.V=2:=by
   have Yi:Fintype.card qm.Vert ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_surjective qm.src
     (fun u=>by induction u using Quotient.ind with | _ x=>exact⟨x,rfl⟩)
   have vt:2 ≤ Fintype.card qm.Vert:=by
    have hc:({qm.src 0,qm.src 1}:Finset qm.Vert).card=2:=by
     rw[m8 (by simp[Yv]),Finset.card_singleton]
    have ww := Finset.card_le_univ ({qm.src 0,qm.src 1}:Finset qm.Vert)
    omega
   rw[DartMap.V,qd]
   dsimp only[DartMap.Vert] at Yi vt ⊢
   have xc:Fintype.card (Fin 2)=2:=rfl
   omega
  have h1:qh.V=qm.V+1:=qm.aM 0
  have h2:qi.V=qh.V:=qh.X5 none t
  omega
 have cS : ∀ v:qh.Vert,v=qh.src none ∨ v=C9 (qm.src 0) ∨ v=C9 (qm.src 1):=by
  intro v;induction v using Quotient.ind with
  | _ o =>
   change qh.src o=qh.src none ∨ qh.src o=C9 (qm.src 0) ∨ qh.src o=C9 (qm.src 1)
   rcases o with _ | (_ | x)
   · exact Or.inl rfl
   ·
    right;left
    rw[M9 0]
    exact (qa qh.σ _ _).mpr
     ((eB _ _ _).mpr (q1 qm.σ 0))
   ·
    fin_cases x
    · exact Or.inr (Or.inl (M9 0).symm)
    · exact Or.inr (Or.inr (M9 1).symm)
 refine⟨_,inferInstance,qi,E6,H7,uw,fun a b => ?_⟩
 refine⟨fun h=>h.1,fun Ws => ?_⟩
 obtain⟨u,rfl⟩:=D3.surjective a
 obtain⟨v,rfl⟩:=D3.surjective b
 have Wz:u≠v:=fun h=>Ws (congrArg D3 h)
 rw[x8]
 rcases cS u with rfl | rfl | rfl <;> rcases cS v with rfl | rfl | rfl
 · exact (Wz rfl).elim
 · exact Or.inl ((d5 _).mpr rfl)
 · exact Or.inr (Or.inl ⟨rfl,eG.symm⟩)
 · exact Or.inl ((d5 _).mpr rfl).symm
 · exact (Wz rfl).elim
 · exact Or.inl (aP _ _ ((tR _ _).mpr Yv))
 · exact Or.inr (Or.inr ⟨eG.symm,rfl⟩)
 · exact Or.inl (aP _ _ ((tR _ _).mpr Yv.symm))
 · exact (Wz rfl).elim
lemma Ee :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ M.zf ∧ M.V=4 ∧
   (∀ u v:M.Vert,M.graph.Adj u v ↔ u≠v):=by
 obtain⟨g6,_,B1,U8,Y3,m0,V5⟩:=uR
 obtain⟨qe⟩:=U8.1.1
 have S2:B1.σ qe≠qe:=by
  intro yr
  have hQ : ∃ w:B1.Vert,w≠B1.src qe ∧ w≠B1.dst qe:=by
   by_contra Wx;push Not at Wx
   have Wr:(Finset.univ:Finset B1.Vert) ⊆ {B1.src qe,B1.dst qe}:=by
    intro w _
    by_cases hw:w=B1.src qe
    · simp[hw]
    · simp[Wx w hw]
   have Zf:Fintype.card B1.Vert ≤ 2 :=
    (Finset.card_le_card Wr).trans Finset.card_le_two
   rw[DartMap.V,qd] at m0
   dsimp only[DartMap.Vert] at Zf m0
   omega
  obtain⟨w,Zh,Zq⟩:=hQ
  obtain⟨_,e,hes,het⟩:=(V5 (B1.src qe) w).mpr Zh.symm
  have Zk:e=qe:=zg B1.σ yr ((qa B1.σ qe e).mp hes.symm)
  exact Zq (het.symm.trans (congrArg B1.dst Zk))
 obtain⟨Ev,_,a6,kW,lQ,ι,x',D2,J3,W1,sW⟩ :=
  B1.pD U8 Y3 (by omega) qe S2
 let z:=B1.src qe
 let B5:=B1.dst qe
 let C3:=B1.dst (B1.σ⁻¹ qe)
 have sY:B1.src (B1.σ⁻¹ qe)=z:=by
  have h:=B1.src_σ (B1.σ⁻¹ qe)
  have h2:B1.σ (B1.σ⁻¹ qe)=qe:=by simp
  rw[h2] at h
  exact h.symm
 have Mg:B1.σ⁻¹ qe≠qe:=fun h=>S2 (by
  have h2:B1.σ (B1.σ⁻¹ qe)=qe:=by simp
  rwa[h] at h2)
 have kp:C3≠B5:=fun h=>Mg (Y3.2 _ qe sY h)
 have jq:B5≠z:=(Y3.1 qe).symm
 have ko:C3≠z:=fun h=>Y3.1 (B1.σ⁻¹ qe) (sY.trans h.symm)
 have Rv:({z,B5,C3}:Finset B1.Vert)=Finset.univ:=by
  apply Finset.eq_univ_of_card
  rw[m8,m8,Finset.card_singleton]
  · rw[DartMap.V,qd] at m0;exact m0.symm
  · simp[kp.symm]
  · simp[jq.symm,ko.symm]
 have nA : ∀ u:B1.Vert,u=z ∨ u=B5 ∨ u=C3:=by
  intro u
  have:u ∈ ({z,B5,C3}:Finset B1.Vert):=by rw[Rv];exact Finset.mem_univ u
  simpa using this
 have fN:a6.V=4:=by
  rw[DartMap.V,qd]
  let s3:Finset a6.Vert:=Finset.univ.image ι
  have v6:(Finset.univ:Finset a6.Vert)=insert x' s3:=by
   ext v
   simp only[Finset.mem_univ,Finset.mem_insert,s3,Finset.mem_image,true_iff]
   rcases J3 v with rfl | ⟨u,rfl⟩
   · exact Or.inl rfl
   · exact Or.inr ⟨u,trivial,rfl⟩
  have Dg:x' ∉ s3:=by
   simp only[s3,Finset.mem_image]
   rintro⟨u,_,hu⟩
   exact D2 u hu
  rw[← Finset.card_univ,v6,m8 Dg,
   Finset.card_image_of_injective _ ι.injective,Finset.card_univ]
  rw[DartMap.V,qd] at m0
  dsimp only[DartMap.Vert] at m0 ⊢
  omega
 refine⟨Ev,inferInstance,a6,kW,lQ,fN,fun a b => ?_⟩
 refine⟨fun h=>h.1,fun Ws => ?_⟩
 rcases J3 a with rfl | ⟨u,rfl⟩ <;> rcases J3 b with rfl | ⟨v,rfl⟩
 · exact (Ws rfl).elim
 · exact (sW v).mpr (nA v)
 · exact ((sW u).mpr (nA u)).symm
 · exact (W1 u v).mpr ((V5 u v).mpr (fun h=>Ws (congrArg ι h)))
lemma qJ {V:Type} [Fintype V] (G:SimpleGraph V) (k : ℕ)
  (E5:Fintype.card V=k+1) (B2:IsKVertexConnected G k)
  {u v:V} (Ws:u≠v):G.Adj u v:=by
 let X:Finset V:=Finset.univ \ {u,v}
 have mC:({u,v}:Finset V).card=2:=by
  rw[m8 (by simp[Ws]),Finset.card_singleton]
 have zP:X.card < k:=by
  have F1:Disjoint X {u,v}:=Finset.sdiff_disjoint
  have Tg:X∪{u,v}=Finset.univ :=
   Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hc:=Finset.card_union_of_disjoint F1
  rw[Tg,Finset.card_univ,E5,mC] at hc
  omega
 have hc:=B2.2 X zP
 have hu:u ∈ ((X:Set V)ᶜ):=by simp[X]
 have hv:v ∈ ((X:Set V)ᶜ):=by simp[X]
 obtain⟨wk⟩:=hc.preconnected ⟨u,hu⟩ ⟨v,hv⟩
 cases wk with
 | nil=>exact (Ws rfl).elim
 | @cons _ w _ hadj _ =>
  have hw:w.1=u ∨ w.1=v:=by
   have hm:=w.2
   simp only[X,Finset.coe_sdiff,Finset.coe_univ,Finset.coe_insert,
    Finset.coe_singleton,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_univ,true_and,
    not_not,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
   exact hm
  rcases hw with T2 | T2
  · exact (hadj.ne (Subtype.ext T2.symm)).elim
  · exact T2 ▸ hadj
lemma El {V:Type} [Fintype V] (G:SimpleGraph V)
  (E5:Fintype.card V=3) (h2conn:IsKVertexConnected G 2) :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 obtain⟨D,_,M,Xb,_,hMV,hadjM⟩:=uR
 rw[DartMap.V,qd] at hMV
 let e:V ≃ M.Vert:=Fintype.equivOfCardEq (E5.trans hMV.symm)
 refine⟨D,inferInstance,M,Xb,e,fun u v => ?_⟩
 rw[hadjM,e.injective.ne_iff]
 exact⟨fun h=>h.ne,qJ G 2 E5 h2conn⟩
lemma Rf {V:Type} [Fintype V] (G:SimpleGraph V)
  (E5:Fintype.card V=4) (h3conn:IsKVertexConnected G 3) :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 obtain⟨D,_,M,Xb,_,hMV,hadjM⟩:=Ee
 rw[DartMap.V,qd] at hMV
 let e:V ≃ M.Vert:=Fintype.equivOfCardEq (E5.trans hMV.symm)
 refine⟨D,inferInstance,M,Xb,e,fun u v => ?_⟩
 rw[hadjM,e.injective.ne_iff]
 exact⟨fun h=>h.ne,qJ G 3 E5 h3conn⟩
end
end A6
namespace A1
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
def B3 {A7 A8:Type} (qh:DartMap A7) (qi:DartMap A8) (qe:A7) (qq:A8) :
  DartMap (A7 ⊕ A8) where
 α := Equiv.Perm.sumCongr qh.α qi.α
 σ := Equiv.Perm.sumCongr qh.σ qi.σ * Equiv.swap (Sum.inl qe) (Sum.inr qq)
 α_sq s:=by rcases s with x | y <;> simp[qh.α_sq,qi.α_sq]
 α_ne s:=by rcases s with x | y <;> simp[qh.α_ne,qi.α_ne]
private lemma k2 {A:Type} (inst1 inst2:DecidableEq A) (a b:A) :
  @Equiv.swap A inst1 a b = @Equiv.swap A inst2 a b:=by
 rw[Subsingleton.elim inst1 inst2]
lemma Mv {A7 A8:Type} (qh:DartMap A7) (qi:DartMap A8) (qe:A7) (qq:A8) :
  (B3 qh qi qe qq).φ =
   Equiv.Perm.sumCongr qh.φ qi.φ * Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)):=by
 ext s
 rcases s with x | y
 ·
  by_cases hx:x=qh.α qe
  ·
   subst x
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inl (qh.α (qh.α qe)))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inl (qh.α qe)))
   rw[qh.α_sq,Equiv.swap_apply_left,Equiv.swap_apply_left]
   change Sum.inr (qi.σ qq)=Sum.inr (qi.σ (qi.α (qi.α qq)))
   rw[qi.α_sq]
  ·
   have hαx:qh.α x≠qe:=fun h=>hx (by rw[← h,qh.α_sq])
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inl (qh.α x))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inl x))
   rw[m7 (fun h=>hαx (Sum.inl.inj h)) Sum.inl_ne_inr,
     m7 (fun h=>hx (Sum.inl.inj h)) Sum.inl_ne_inr]
   rfl
 ·
  by_cases hy:y=qi.α qq
  ·
   subst y
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inr (qi.α (qi.α qq)))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inr (qi.α qq)))
   rw[qi.α_sq,Equiv.swap_apply_right,Equiv.swap_apply_right]
   change Sum.inl (qh.σ qe)=Sum.inl (qh.σ (qh.α (qh.α qe)))
   rw[qh.α_sq]
  ·
   have hαy:qi.α y≠qq:=fun h=>hy (by rw[← h,qi.α_sq])
   change (Equiv.Perm.sumCongr qh.σ qi.σ)
    (Equiv.swap (Sum.inl qe) (Sum.inr qq) (Sum.inr (qi.α y))) =
    (Equiv.Perm.sumCongr qh.φ qi.φ)
     (Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)) (Sum.inr y))
   rw[m7 Sum.inr_ne_inl (fun h=>hαy (Sum.inr.inj h)),
     m7 Sum.inr_ne_inl (fun h=>hy (Sum.inr.inj h))]
   rfl
lemma Pd {A7 A8:Type} [Fintype A7] [Fintype A8]
  (qh:DartMap A7) (qi:DartMap A8) (qe:A7) (qq:A8)
  (D7:qh.qj) (E6:qi.qj) :
  (B3 qh qi qe qq).qj ∧
  ∃ (zt:qh.Vert ↪ (B3 qh qi qe qq).Vert)
   (ze:qi.Vert ↪ (B3 qh qi qe qq).Vert),
   (∀ x:A7,zt (qh.src x)=(B3 qh qi qe qq).src (Sum.inl x)) ∧
   (∀ y:A8,ze (qi.src y)=(B3 qh qi qe qq).src (Sum.inr y)) ∧
   zt (qh.src qe)=ze (qi.src qq) ∧
   (∀ u:qh.Vert,∀ v:qi.Vert,zt u=ze v ↔ u=qh.src qe ∧ v=qi.src qq) ∧
   (∀ w:(B3 qh qi qe qq).Vert,(∃ u,w=zt u) ∨ (∃ v,w=ze v)) ∧
   (∀ C0 C6:qh.Vert,(B3 qh qi qe qq).graph.Adj (zt C0) (zt C6) ↔ qh.graph.Adj C0 C6) ∧
   (∀ D6 E1:qi.Vert,(B3 qh qi qe qq).graph.Adj (ze D6) (ze E1) ↔ qi.graph.Adj D6 E1) ∧
   (∀ u:qh.Vert,∀ v:qi.Vert,u≠qh.src qe → v≠qi.src qq →
    ¬ (B3 qh qi qe qq).graph.Adj (zt u) (ze v)):=by
 let M:=B3 qh qi qe qq
 let G4:=Equiv.Perm.sumCongr qh.σ qi.σ
 have qS:=qf qh.σ qi.σ qe qq
 have hMσ : M.σ = G4 * @Equiv.swap (A7 ⊕ A8) (Classical.decEq _) (Sum.inl qe) (Sum.inr qq):=by
  dsimp[M,B3,G4];rw[k2 _ (Classical.decEq _)]
 have vg:=z1 G4 qS
 have u0 : ∀ a b:A7,M.σ.SameCycle (Sum.inl a) (Sum.inl b) ↔ qh.σ.SameCycle a b:=by
  intro a b
  rw[hMσ,vg]
  simp only[G4,za,
   show ∀ x:A7,¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qq) (Sum.inl x) from
    fun x h=>qf qh.σ qi.σ x qq h.symm,or_false]
  exact⟨fun h=>h.elim id (fun ⟨h1,h2⟩=>h1.symm.trans h2),fun h=>Or.inl h⟩
 have t7 : ∀ a b:A8,M.σ.SameCycle (Sum.inr a) (Sum.inr b) ↔ qi.σ.SameCycle a b:=by
  intro a b
  rw[hMσ,vg]
  simp only[G4,q7,qf,false_or]
  exact⟨fun h=>h.elim id (fun ⟨h1,h2⟩=>h1.symm.trans h2),fun h=>Or.inl h⟩
 have jA : ∀ a:A7,∀ b:A8,M.σ.SameCycle (Sum.inl a) (Sum.inr b) ↔
   qh.σ.SameCycle qe a ∧ qi.σ.SameCycle qq b:=by
  intro a b
  rw[hMσ,vg]
  simp only[G4,qf,za,
   q7,
   show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr qq) (Sum.inl a) from
    fun h=>qf qh.σ qi.σ a qq h.symm,
   or_false,false_or]
 let zt:qh.Vert ↪ M.Vert :=
  {
   toFun:=fun u=>Quotient.liftOn u (fun x=>M.src (Sum.inl x))
    (fun a b Wu=>(qa M.σ _ _).mpr ((u0 a b).mpr Wu))
   inj' := fun u v h=>by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qh.σ a b).mpr ((u0 a b).mp ((qa M.σ _ _).mp h)) }
 let ze:qi.Vert ↪ M.Vert :=
  {
   toFun:=fun u=>Quotient.liftOn u (fun y=>M.src (Sum.inr y))
    (fun a b Wu=>(qa M.σ _ _).mpr ((t7 a b).mpr Wu))
   inj' := fun u v h=>by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qi.σ a b).mpr ((t7 a b).mp ((qa M.σ _ _).mp h)) }
 have Pz : ∀ x:A7,zt (qh.src x)=M.src (Sum.inl x):=fun _ => rfl
 have d9 : ∀ y:A8,ze (qi.src y)=M.src (Sum.inr y):=fun _ => rfl
 have G7 : ∀ u:qh.Vert,∀ v:qi.Vert,zt u=ze v ↔ u=qh.src qe ∧ v=qi.src qq:=by
  intro u v
  induction u using Quotient.ind with | _ a =>
  induction v using Quotient.ind with | _ b =>
  change zb M.σ (Sum.inl a)=zb M.σ (Sum.inr b) ↔
   zb qh.σ a=zb qh.σ qe ∧ zb qi.σ b=zb qi.σ qq
  rw[qa,jA,qa,qa]
  exact⟨fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩,fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩⟩
 have dG:zt (qh.src qe)=ze (qi.src qq):=(G7 _ _).mpr ⟨rfl,rfl⟩
 have J3 : ∀ w:M.Vert,(∃ u,w=zt u) ∨ (∃ v,w=ze v):=by
  intro w;induction w using Quotient.ind with
  | _ s =>
   rcases s with x | y
   · exact Or.inl ⟨qh.src x,rfl⟩
   · exact Or.inr ⟨qi.src y,rfl⟩
 have N9 : ∀ C0 C6:qh.Vert,M.graph.Adj (zt C0) (zt C6) ↔ qh.graph.Adj C0 C6:=by
  intro C0 C6
  constructor
  ·
   rintro⟨Ws,x | y,hs,ht⟩
   ·
    exact⟨fun h=>Ws (congrArg zt h),x,
     zt.injective (by change M.src (Sum.inl x)=zt C0;exact hs),
     zt.injective (by change M.src (Sum.inl (qh.α x))=zt C6;exact ht)⟩
   ·
    obtain⟨yz,_⟩:=(G7 C0 (qi.src y)).mp hs.symm
    obtain⟨hu2,_⟩:=(G7 C6 (qi.dst y)).mp ht.symm
    exact (Ws (congrArg zt (yz.trans hu2.symm))).elim
  ·
   rintro⟨Ws,x,rfl,rfl⟩
   exact⟨fun h=>Ws (zt.injective h),Sum.inl x,rfl,rfl⟩
 have G6 : ∀ D6 E1:qi.Vert,M.graph.Adj (ze D6) (ze E1) ↔ qi.graph.Adj D6 E1:=by
  intro D6 E1
  constructor
  ·
   rintro⟨Ws,x | y,hs,ht⟩
   ·
    obtain⟨_,Zr⟩:=(G7 (qh.src x) D6).mp hs
    obtain⟨_,Zy⟩:=(G7 (qh.dst x) E1).mp ht
    exact (Ws (congrArg ze (Zr.trans Zy.symm))).elim
   ·
    exact⟨fun h=>Ws (congrArg ze h),y,
     ze.injective (by change M.src (Sum.inr y)=ze D6;exact hs),
     ze.injective (by change M.src (Sum.inr (qi.α y))=ze E1;exact ht)⟩
  ·
   rintro⟨Ws,y,rfl,rfl⟩
   exact⟨fun h=>Ws (ze.injective h),Sum.inr y,rfl,rfl⟩
 have b9 : ∀ u:qh.Vert,∀ v:qi.Vert,u≠qh.src qe → v≠qi.src qq →
   ¬ M.graph.Adj (zt u) (ze v):=by
  rintro u v hu hv ⟨_,x | y,hs,ht⟩
  · exact hv (((G7 (qh.dst x) v).mp ht).2)
  · exact hu (((G7 u (qi.src y)).mp hs.symm).1)
 have B2:M.z4:=by
  have:Nonempty M.Vert:=⟨zt (qh.src qe)⟩
  have a1 : ∀ w:M.Vert,M.graph.Reachable (zt (qh.src qe)) w:=by
   intro w
   rcases J3 w with ⟨u,rfl⟩ | ⟨v,rfl⟩
   ·
    let w8:qh.graph →g M.graph:=⟨zt,fun h=>(N9 _ _).mpr h⟩
    exact SimpleGraph.Reachable.map w8 (D7.1.2 (qh.src qe) u)
   ·
    rw[dG]
    let t2:qi.graph →g M.graph:=⟨ze,fun h=>(G6 _ _).mpr h⟩
    exact SimpleGraph.Reachable.map t2 (E6.1.2 (qi.src qq) v)
  exact⟨⟨Sum.inl qe⟩,⟨fun a b=>(a1 a).symm.trans (a1 b)⟩⟩
 have hE:M.E=qh.E+qi.E:=by
  have h1:=qh.H6
  have h2:=qi.H6
  have h3:=M.H6
  have hc:Fintype.card (A7 ⊕ A8)=Fintype.card A7+Fintype.card A8:=Fintype.card_sum
  omega
 have hV:M.V+1=qh.V+qi.V:=by
  change qp M.σ + 1=qh.V+qi.V
  rw[hMσ]
  have h1:=qx G4 qS
  have h2:=eK qh.σ qi.σ
  dsimp only[G4,V] at h1 h2 ⊢
  omega
 have hF:M.F+1=qh.F+qi.F:=by
  change qp M.φ + 1=qh.F+qi.F
  have hMφ : M.φ = Equiv.Perm.sumCongr qh.φ qi.φ *
    @Equiv.swap (A7 ⊕ A8) (Classical.decEq _) (Sum.inl (qh.α qe)) (Sum.inr (qi.α qq)):=by
   rw[Mv];congr 1;exact k2 _ (Classical.decEq _) _ _
  rw[hMφ]
  have h1:=qx _
   (qf qh.φ qi.φ (qh.α qe) (qi.α qq))
  have h2:=eK qh.φ qi.φ
  dsimp only[F] at h1 h2 ⊢
  omega
 have Ub:1 ≤ qh.V:=by
  rw[DartMap.V,qd];exact Fintype.card_pos_iff.mpr ⟨qh.src qe⟩
 have Vd:1 ≤ qh.F:=by
  rw[DartMap.F,qd];exact Fintype.card_pos_iff.mpr ⟨qh.face qe⟩
 have Xb:M.qj:=⟨B2,by have:=D7.2;have:=E6.2;omega⟩
 exact⟨Xb,zt,ze,Pz,d9,dG,G7,J3,N9,G6,b9⟩
def T0 {A7 A8:Type} (qh:DartMap A7) (qi:DartMap A8) (qe:A7) (qq:A8) :
  DartMap (A7 ⊕ A8) where
 α := Equiv.Perm.sumCongr qh.α qi.α
 σ := Equiv.Perm.sumCongr qh.σ qi.σ *
   Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
   Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))
 α_sq s:=by rcases s with x | y <;> simp[qh.α_sq,qi.α_sq]
 α_ne s:=by rcases s with x | y <;> simp[qh.α_ne,qi.α_ne]
lemma Mr {A7 A8:Type} (qh:DartMap A7) (qi:DartMap A8) (qe:A7) (qq:A8)
  (H0:qh.zf) (H7:qi.zf) :
  (T0 qh qi qe qq).φ =
   Equiv.Perm.sumCongr qh.φ qi.φ *
    Equiv.swap (Sum.inl qe) (Sum.inr (qi.φ⁻¹ (qi.α qq))) *
    Equiv.swap (Sum.inr (qi.α qq)) (Sum.inl (qh.φ⁻¹ qe)):=by
 have fS:qh.α (qh.σ⁻¹ qe)=qh.φ⁻¹ qe:=by
  apply qh.φ.injective;simp[DartMap.φ,qh.α_sq]
 have mR:qi.α (qi.σ⁻¹ (qi.α qq))=qi.φ⁻¹ (qi.α qq):=by
  apply qi.φ.injective;simp[DartMap.φ,qi.α_sq]
 have j3:qh.φ⁻¹ qe≠qe:=by
  intro h
  have hd:qh.φ qe=qe:=by have:=congrArg qh.φ h;simpa using this.symm
  exact H0.1 qe (by rw[← qh.src_φ qe,hd])
 have l8:qi.φ⁻¹ (qi.α qq)≠qi.α qq:=by
  intro h
  have hd:qi.φ (qi.α qq)=qi.α qq:=by have:=congrArg qi.φ h;simpa using this.symm
  exact H7.1 (qi.α qq) (by rw[← qi.src_φ (qi.α qq),hd])
 have wE:qh.σ⁻¹ qe≠qh.α qe:=fun h=>j3 (by rw[← fS,h,qh.α_sq])
 have tG:qi.σ⁻¹ (qi.α qq)≠qq:=fun h=>l8 (by rw[← mR,h])
 ext s
 rcases s with x | y
 ·
  by_cases Xi:x=qe
  ·
   subst x
   change (Equiv.Perm.sumCongr qh.σ qi.σ *
    Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
    Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inl (qh.α qe)) = _
   simp only[m9]
   rw[m7 Sum.inl_ne_inr (fun h=>wE.symm (Sum.inl.inj h)),
     Equiv.swap_apply_left,
     m7 Sum.inl_ne_inr (fun h=>j3.symm (Sum.inl.inj h)),
     Equiv.swap_apply_left]
   change Sum.inr (qi.σ (qi.σ⁻¹ (qi.α qq)))=Sum.inr (qi.φ (qi.φ⁻¹ (qi.α qq)))
   simp
  ·
   by_cases Yj:x=qh.φ⁻¹ qe
   ·
    subst x
    have hαx:qh.α (qh.φ⁻¹ qe)=qh.σ⁻¹ qe:=by rw[← fS,qh.α_sq]
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inl (qh.α (qh.φ⁻¹ qe))) = _
    rw[hαx]
    simp only[m9]
    rw[Equiv.swap_apply_right,
      m7 Sum.inr_ne_inl (fun h=>tG.symm (Sum.inr.inj h)),
      Equiv.swap_apply_right,
      m7 Sum.inr_ne_inl (fun h=>l8.symm (Sum.inr.inj h))]
    change Sum.inr (qi.σ qq)=Sum.inr (qi.σ (qi.α (qi.α qq)))
    rw[qi.α_sq]
   ·
    have hα1:qh.α x≠qh.α qe:=fun h=>Xi (qh.α.injective h)
    have hα2:qh.α x≠qh.σ⁻¹ qe:=fun h=>Yj (by rw[← fS,← h,qh.α_sq])
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inl (qh.α x)) = _
    simp only[m9]
    rw[m7 Sum.inl_ne_inr (fun h=>hα2 (Sum.inl.inj h)),
      m7 (fun h=>hα1 (Sum.inl.inj h)) Sum.inl_ne_inr,
      m7 Sum.inl_ne_inr (fun h=>Yj (Sum.inl.inj h)),
      m7 (fun h=>Xi (Sum.inl.inj h)) Sum.inl_ne_inr]
    rfl
 ·
  by_cases Xu:y=qi.α qq
  ·
   subst y
   change (Equiv.Perm.sumCongr qh.σ qi.σ *
    Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
    Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inr (qi.α (qi.α qq))) = _
   rw[qi.α_sq]
   simp only[m9]
   rw[Equiv.swap_apply_left,
     m7 (fun h=>wE (Sum.inl.inj h)) Sum.inl_ne_inr,
     Equiv.swap_apply_left,
     m7 (fun h=>j3 (Sum.inl.inj h)) Sum.inl_ne_inr]
   change Sum.inl (qh.σ (qh.σ⁻¹ qe))=Sum.inl (qh.φ (qh.φ⁻¹ qe))
   simp
  ·
   by_cases yv:y=qi.φ⁻¹ (qi.α qq)
   ·
    subst y
    have hαy:qi.α (qi.φ⁻¹ (qi.α qq))=qi.σ⁻¹ (qi.α qq):=by rw[← mR,qi.α_sq]
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inr (qi.α (qi.φ⁻¹ (qi.α qq)))) = _
    rw[hαy]
    simp only[m9]
    rw[m7 (fun h=>tG (Sum.inr.inj h)) Sum.inr_ne_inl,
      Equiv.swap_apply_right,
      m7 (fun h=>l8 (Sum.inr.inj h)) Sum.inr_ne_inl,
      Equiv.swap_apply_right]
    change Sum.inl (qh.σ (qh.α qe))=Sum.inl (qh.φ qe)
    rfl
   ·
    have hα1:qi.α y≠qq:=fun h=>Xu (by rw[← h,qi.α_sq])
    have hα2:qi.α y≠qi.σ⁻¹ (qi.α qq):=fun h=>yv (by rw[← mR,← h,qi.α_sq])
    change (Equiv.Perm.sumCongr qh.σ qi.σ *
     Equiv.swap (Sum.inl (qh.α qe)) (Sum.inr (qi.σ⁻¹ (qi.α qq))) *
     Equiv.swap (Sum.inr qq) (Sum.inl (qh.σ⁻¹ qe))) (Sum.inr (qi.α y)) = _
    simp only[m9]
    rw[m7 (fun h=>hα1 (Sum.inr.inj h)) Sum.inr_ne_inl,
      m7 Sum.inr_ne_inl (fun h=>hα2 (Sum.inr.inj h)),
      m7 (fun h=>Xu (Sum.inr.inj h)) Sum.inr_ne_inl,
      m7 Sum.inr_ne_inl (fun h=>yv (Sum.inr.inj h))]
    rfl
lemma Jo {A7 A8:Type} [Fintype A7] [Fintype A8]
  (qh:DartMap A7) (qi:DartMap A8) (qe:A7) (qq:A8)
  (D7:qh.qj) (H0:qh.zf)
  (E6:qi.qj) (H7:qi.zf) :
  (T0 qh qi qe qq).qj ∧
  ∃ (zt:qh.Vert ↪ (T0 qh qi qe qq).Vert)
   (ze:qi.Vert ↪ (T0 qh qi qe qq).Vert),
   zt (qh.src qe)=ze (qi.src qq) ∧
   zt (qh.dst qe)=ze (qi.dst qq) ∧
   (∀ u:qh.Vert,∀ v:qi.Vert,zt u=ze v ↔
    (u=qh.src qe ∧ v=qi.src qq) ∨ (u=qh.dst qe ∧ v=qi.dst qq)) ∧
   (∀ w:(T0 qh qi qe qq).Vert,(∃ u,w=zt u) ∨ (∃ v,w=ze v)) ∧
   (∀ C0 C6:qh.Vert,(T0 qh qi qe qq).graph.Adj (zt C0) (zt C6) ↔ qh.graph.Adj C0 C6) ∧
   (∀ D6 E1:qi.Vert,(T0 qh qi qe qq).graph.Adj (ze D6) (ze E1) ↔ qi.graph.Adj D6 E1) ∧
   (∀ u:qh.Vert,∀ v:qi.Vert,
    u≠qh.src qe → u≠qh.dst qe → v≠qi.src qq → v≠qi.dst qq →
    ¬ (T0 qh qi qe qq).graph.Adj (zt u) (ze v)):=by
 let M:=T0 qh qi qe qq
 let a₁ := qh.α qe
 let E9:=qi.σ⁻¹ (qi.α qq)
 let a₂ := qh.σ⁻¹ qe
 let G1:=qq
 have xH:qh.src a₁ = qh.dst qe:=rfl
 have xD:qi.src E9=qi.dst qq:=by
  have h:=qi.src_σ E9
  have h2:qi.σ E9=qi.α qq:=by simp[E9]
  rw[h2] at h;exact h.symm
 have qX:qh.src a₂ = qh.src qe:=by
  have h:=qh.src_σ a₂
  have h2:qh.σ a₂ = qe:=by simp[a₂]
  rw[h2] at h;exact h.symm
 have jK:qh.src qe≠qh.dst qe:=H0.1 qe
 have gE:qi.src qq≠qi.dst qq:=H7.1 qq
 have fJ : ¬ qh.σ.SameCycle a₁ a₂ := fun h=>by
  have hs:qh.src a₁ = qh.src a₂ := (qa qh.σ a₁ a₂).mpr h
  exact jK ((qX.symm.trans hs.symm).trans xH)
 have cV : ¬ qi.σ.SameCycle E9 G1:=fun h=>by
  have hs:qi.src E9=qi.src G1:=(qa qi.σ E9 G1).mpr h
  exact gE (hs.symm.trans xD)
 let G4:=Equiv.Perm.sumCongr qh.σ qi.σ
 let C2:=G4 * @Equiv.swap (A7 ⊕ A8) (Classical.decEq _) (Sum.inl a₁) (Sum.inr E9)
 have hMσ : M.σ = C2 * @Equiv.swap (A7 ⊕ A8) (Classical.decEq _) (Sum.inr G1) (Sum.inl a₂):=by
  dsimp[M,T0,C2,G4,a₁,E9,a₂,G1]
  congr 1
  · congr 1;exact k2 _ (Classical.decEq _) _ _
  · exact k2 _ (Classical.decEq _) _ _
 have qC : ¬ G4.SameCycle (Sum.inl a₁) (Sum.inr E9) :=
  qf qh.σ qi.σ a₁ E9
 have R4:=z1 G4 qC
 have qQ : ¬ C2.SameCycle (Sum.inr G1) (Sum.inl a₂):=by
  rw[R4]
  rintro (h | ⟨h1,_⟩)
  · exact qf qh.σ qi.σ a₂ G1 h.symm
  ·
   rcases h1 with h1 | h1
   · exact qf qh.σ qi.σ a₁ G1 h1
   · exact cV ((q7 qh.σ qi.σ E9 G1).mp h1)
 have fQ:=z1 C2 qQ
 have u0 : ∀ x y:A7,M.σ.SameCycle (Sum.inl x) (Sum.inl y) ↔ qh.σ.SameCycle x y:=by
  intro x y
  rw[hMσ,fQ]
  have r3 : ∀ z:A7,C2.SameCycle (Sum.inr G1) (Sum.inl z) ↔ False:=by
   intro z;rw[R4]
   simp[G4,qf,q7,cV,
    show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr G1) (Sum.inl z) from
     fun h=>qf qh.σ qi.σ z G1 h.symm]
  have vv : ∀ z:A7,C2.SameCycle (Sum.inl a₂) (Sum.inl z) ↔ qh.σ.SameCycle a₂ z:=by
   intro z;rw[R4]
   simp[G4,za,fJ,
    show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr E9) (Sum.inl a₂) from
     fun h=>qf qh.σ qi.σ a₂ E9 h.symm]
  have vi:C2.SameCycle (Sum.inl x) (Sum.inl y) ↔ qh.σ.SameCycle x y:=by
   rw[R4]
   simp only[G4,za,
    show ∀ z:A7,¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr E9) (Sum.inl z) from
     fun z h=>qf qh.σ qi.σ z E9 h.symm,or_false]
   exact⟨fun h=>h.elim id (fun ⟨h1,h2⟩=>h1.symm.trans h2),fun h=>Or.inl h⟩
  rw[vi,r3 x,r3 y,vv x,vv y]
  simp only[false_or]
  exact⟨fun h=>h.elim id (fun ⟨h1,h2⟩=>h1.symm.trans h2),fun h=>Or.inl h⟩
 have t7 : ∀ x y:A8,M.σ.SameCycle (Sum.inr x) (Sum.inr y) ↔ qi.σ.SameCycle x y:=by
  intro x y
  rw[hMσ,fQ]
  have r3 : ∀ z:A8,C2.SameCycle (Sum.inl a₂) (Sum.inr z) ↔ False:=by
   intro z;rw[R4]
   simp[G4,qf,za,fJ,
    show ¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr E9) (Sum.inl a₂) from
     fun h=>qf qh.σ qi.σ a₂ E9 h.symm]
  have vp : ∀ z:A8,C2.SameCycle (Sum.inr G1) (Sum.inr z) ↔ qi.σ.SameCycle G1 z:=by
   intro z;rw[R4]
   simp[G4,q7,qf,cV]
  have vi:C2.SameCycle (Sum.inr x) (Sum.inr y) ↔ qi.σ.SameCycle x y:=by
   rw[R4]
   simp only[G4,q7,qf,false_or]
   exact⟨fun h=>h.elim id (fun ⟨h1,h2⟩=>h1.symm.trans h2),fun h=>Or.inl h⟩
  rw[vi,r3 x,r3 y,vp x,vp y]
  simp only[or_false]
  exact⟨fun h=>h.elim id (fun ⟨h1,h2⟩=>h1.symm.trans h2),fun h=>Or.inl h⟩
 have jA : ∀ x:A7,∀ y:A8,M.σ.SameCycle (Sum.inl x) (Sum.inr y) ↔
   (qh.σ.SameCycle a₂ x ∧ qi.σ.SameCycle G1 y) ∨
   (qh.σ.SameCycle a₁ x ∧ qi.σ.SameCycle E9 y):=by
  intro x y
  rw[hMσ,fQ,R4,R4,R4,R4,R4]
  simp only[G4,qf,za,
   q7,fJ,cV,
   show ∀ z:A7,¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr E9) (Sum.inl z) from
    fun z h=>qf qh.σ qi.σ z E9 h.symm,
   show ∀ z:A7,¬ (Equiv.Perm.sumCongr qh.σ qi.σ).SameCycle (Sum.inr G1) (Sum.inl z) from
    fun z h=>qf qh.σ qi.σ z G1 h.symm]
  tauto
 let zt:qh.Vert ↪ M.Vert :=
  {
   toFun:=fun u=>Quotient.liftOn u (fun x=>M.src (Sum.inl x))
    (fun a b Wu=>(qa M.σ _ _).mpr ((u0 a b).mpr Wu))
   inj' := fun u v h=>by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qh.σ a b).mpr ((u0 a b).mp ((qa M.σ _ _).mp h)) }
 let ze:qi.Vert ↪ M.Vert :=
  {
   toFun:=fun u=>Quotient.liftOn u (fun y=>M.src (Sum.inr y))
    (fun a b Wu=>(qa M.σ _ _).mpr ((t7 a b).mpr Wu))
   inj' := fun u v h=>by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa qi.σ a b).mpr ((t7 a b).mp ((qa M.σ _ _).mp h)) }
 have G7 : ∀ u:qh.Vert,∀ v:qi.Vert,zt u=ze v ↔
   (u=qh.src qe ∧ v=qi.src qq) ∨ (u=qh.dst qe ∧ v=qi.dst qq):=by
  intro u v
  induction u using Quotient.ind with | _ x =>
  induction v using Quotient.ind with | _ y =>
  change zb M.σ (Sum.inl x)=zb M.σ (Sum.inr y) ↔
   (qh.src x=qh.src qe ∧ qi.src y=qi.src qq) ∨
   (qh.src x=qh.dst qe ∧ qi.src y=qi.dst qq)
  rw[qa,jA,← qX,← xH,← xD]
  change _ ↔
   (zb qh.σ x=zb qh.σ a₂ ∧ zb qi.σ y=zb qi.σ G1) ∨
   (zb qh.σ x=zb qh.σ a₁ ∧ zb qi.σ y=zb qi.σ E9)
  simp only[qa]
  exact⟨fun h=>h.imp (fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩) (fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩),
     fun h=>h.imp (fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩) (fun ⟨h1,h2⟩=>⟨h1.symm,h2.symm⟩)⟩
 have aY:zt (qh.src qe)=ze (qi.src qq):=(G7 _ _).mpr (Or.inl ⟨rfl,rfl⟩)
 have eY:zt (qh.dst qe)=ze (qi.dst qq):=(G7 _ _).mpr (Or.inr ⟨rfl,rfl⟩)
 have J3 : ∀ w:M.Vert,(∃ u,w=zt u) ∨ (∃ v,w=ze v):=by
  intro w;induction w using Quotient.ind with
  | _ s =>
   rcases s with x | y
   · exact Or.inl ⟨qh.src x,rfl⟩
   · exact Or.inr ⟨qi.src y,rfl⟩
 have N9 : ∀ C0 C6:qh.Vert,M.graph.Adj (zt C0) (zt C6) ↔ qh.graph.Adj C0 C6:=by
  intro C0 C6
  constructor
  ·
   rintro⟨Ws,x | y,hs,ht⟩
   ·
    exact⟨fun h=>Ws (congrArg zt h),x,
     zt.injective (by change M.src (Sum.inl x)=zt C0;exact hs),
     zt.injective (by change M.src (Sum.inl (qh.α x))=zt C6;exact ht)⟩
   ·
    rcases (G7 C0 (qi.src y)).mp hs.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    rcases (G7 C6 (qi.dst y)).mp ht.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (Ws rfl).elim
    · exact⟨jK,qe,rfl,rfl⟩
    · exact⟨jK.symm,qh.α qe,rfl,by simp[DartMap.dst,qh.α_sq]⟩
    · exact (Ws rfl).elim
  ·
   rintro⟨Ws,x,rfl,rfl⟩
   exact⟨fun h=>Ws (zt.injective h),Sum.inl x,rfl,rfl⟩
 have G6 : ∀ D6 E1:qi.Vert,M.graph.Adj (ze D6) (ze E1) ↔ qi.graph.Adj D6 E1:=by
  intro D6 E1
  constructor
  ·
   rintro⟨Ws,x | y,hs,ht⟩
   ·
    rcases (G7 (qh.src x) D6).mp hs with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases (G7 (qh.dst x) E1).mp ht with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (Ws rfl).elim
    · exact⟨gE,qq,rfl,rfl⟩
    · exact⟨gE.symm,qi.α qq,rfl,by simp[DartMap.dst,qi.α_sq]⟩
    · exact (Ws rfl).elim
   ·
    exact⟨fun h=>Ws (congrArg ze h),y,
     ze.injective (by change M.src (Sum.inr y)=ze D6;exact hs),
     ze.injective (by change M.src (Sum.inr (qi.α y))=ze E1;exact ht)⟩
  ·
   rintro⟨Ws,y,rfl,rfl⟩
   exact⟨fun h=>Ws (ze.injective h),Sum.inr y,rfl,rfl⟩
 have b9 : ∀ u:qh.Vert,∀ v:qi.Vert,
   u≠qh.src qe → u≠qh.dst qe → v≠qi.src qq → v≠qi.dst qq →
   ¬ M.graph.Adj (zt u) (ze v):=by
  rintro u v yz hu2 Zr Zy ⟨_,x | y,hs,ht⟩
  ·
   rcases (G7 (qh.dst x) v).mp ht with ⟨_,rfl⟩ | ⟨_,rfl⟩
   · exact Zr rfl
   · exact Zy rfl
  ·
   rcases (G7 u (qi.src y)).mp hs.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩
   · exact yz rfl
   · exact hu2 rfl
 have B2:M.z4:=by
  have:Nonempty M.Vert:=⟨zt (qh.src qe)⟩
  have a1 : ∀ w:M.Vert,M.graph.Reachable (zt (qh.src qe)) w:=by
   intro w
   rcases J3 w with ⟨u,rfl⟩ | ⟨v,rfl⟩
   ·
    let w8:qh.graph →g M.graph:=⟨zt,fun h=>(N9 _ _).mpr h⟩
    exact SimpleGraph.Reachable.map w8 (D7.1.2 (qh.src qe) u)
   ·
    rw[aY]
    let t2:qi.graph →g M.graph:=⟨ze,fun h=>(G6 _ _).mpr h⟩
    exact SimpleGraph.Reachable.map t2 (E6.1.2 (qi.src qq) v)
  exact⟨⟨Sum.inl qe⟩,⟨fun a b=>(a1 a).symm.trans (a1 b)⟩⟩
 have hE:M.E=qh.E+qi.E:=by
  have h1:=qh.H6
  have h2:=qi.H6
  have h3:=M.H6
  have hc:Fintype.card (A7 ⊕ A8)=Fintype.card A7+Fintype.card A8:=Fintype.card_sum
  omega
 have hV:M.V+2=qh.V+qi.V:=by
  change qp M.σ + 2=qh.V+qi.V
  rw[hMσ]
  have h1:=qx C2 qQ
  have h2:=qx G4 qC
  have h3:=eK qh.σ qi.σ
  dsimp only[C2,G4,V] at h1 h2 h3 ⊢
  omega
 let j5:=qi.α qq
 let j8:=Equiv.Perm.sumCongr qh.φ qi.φ
 let j4:=j8 * @Equiv.swap (A7 ⊕ A8) (Classical.decEq _) (Sum.inl qe) (Sum.inr (qi.φ⁻¹ j5))
 have rK : ¬ j8.SameCycle (Sum.inl qe) (Sum.inr (qi.φ⁻¹ j5)) :=
  qf qh.φ qi.φ qe (qi.φ⁻¹ j5)
 have Bi:j4.SameCycle (Sum.inr j5) (Sum.inl (qh.φ⁻¹ qe)):=by
  dsimp only[j4]
  rw[z1 j8 rK]
  right
  refine⟨Or.inr ?_,Or.inl ?_⟩
  ·
   rw[q7]
   exact⟨1,by simp⟩
  ·
   rw[za]
   exact⟨-1,by simp⟩
 have hF:M.F=qh.F+qi.F:=by
  change qp M.φ = qh.F+qi.F
  have hMφ : M.φ = j4 * @Equiv.swap (A7 ⊕ A8) (Classical.decEq _)
    (Sum.inr j5) (Sum.inl (qh.φ⁻¹ qe)):=by
   rw[Mr qh qi qe qq H0 H7]
   dsimp[j4,j8,j5]
   congr 1
   · congr 1;exact k2 _ (Classical.decEq _) _ _
   · exact k2 _ (Classical.decEq _) _ _
  rw[hMφ]
  have h1:=zi j4 (Sum.inr_ne_inl) Bi
  have h2:=qx j8 rK
  have h3:=eK qh.φ qi.φ
  dsimp only[j4,j8,F] at h1 h2 h3 ⊢
  omega
 have Xb:M.qj:=⟨B2,by have:=D7.2;have:=E6.2;omega⟩
 exact⟨Xb,zt,ze,aY,eY,G7,J3,N9,G6,b9⟩
end
end DartMap
end A1
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
lemma xB {V:Type} (G:SimpleGraph V) (A K:Set V)
  (Yw : ∀ x ∈ A,∀ y,y ∉ A → y ∉ K → ¬ G.Adj x y)
  {x y:V} (hx:x ∈ A∪K) (hy:y ∈ K) (N5:G.Reachable x y) :
  ∃ (z:V) (hz:z ∈ K),(G.induce (A∪K)).Reachable ⟨x,hx⟩ ⟨z,Or.inr hz⟩:=by
 obtain⟨wk⟩:=N5
 induction wk with
 | @nil u=>exact⟨u,hy,.rfl⟩
 | @cons u w t huw _ ih =>
  by_cases huK:u ∈ K
  · exact⟨u,huK,.rfl⟩
  ·
   have pw:u ∈ A:=hx.resolve_right huK
   by_cases hwK:w ∈ K
   ·
    exact⟨w,hwK,SimpleGraph.Adj.reachable
     (show (G.induce (A∪K)).Adj ⟨u,hx⟩ ⟨w,Or.inr hwK⟩ from huw)⟩
   ·
    have nm:w ∈ A:=by_contra fun hnwA=>Yw u pw w hnwA hwK huw
    obtain⟨z,hzK,hrz⟩:=ih (Or.inl nm) hy
    exact⟨z,hzK,(SimpleGraph.Adj.reachable
     (show (G.induce (A∪K)).Adj ⟨u,hx⟩ ⟨w,Or.inl nm⟩ from huw)).trans hrz⟩
private lemma kL {V:Type} [Fintype V] (S:Set V) [Fintype S] {b:V} (hb:b ∉ S) :
  Fintype.card S < Fintype.card V:=by
 have rd:Finset.univ.image (Subtype.val:S → V) ⊂ Finset.univ:=by
  rw[Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  refine⟨b,Finset.mem_univ b,?_⟩
  simp only[Finset.mem_image,Finset.mem_univ,true_and]
  rintro⟨x,Xv⟩;exact hb (Xv ▸ x.2)
 have:=Finset.card_lt_card rd
 rwa[Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,Finset.card_univ] at this
lemma Cc {V:Type} [Fintype V] (G:SimpleGraph V)
  (Ym:3 ≤ Fintype.card V) (B2:G.Connected) (hn2 : ¬ IsKVertexConnected G 2)
  (hwf:zz G)
  (ih : ∀ (W:Type) [Fintype W] (H:SimpleGraph W),
   2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
   ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
    M.qj ∧ ∃ (e:W ≃ M.Vert),∀ u v:W,H.Adj u v ↔ M.graph.Adj (e u) (e v)) :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 have kU : ∃ v:V,¬ (G.induce ({v}ᶜ : Set V)).Connected:=by
  by_contra Wx;push Not at Wx;apply hn2
  refine⟨by omega,fun X hX => ?_⟩
  by_cases h0:X.card=0
  ·
   rw[Finset.card_eq_zero] at h0;subst h0
   let Yp:G ≃g G.induce ((↑(∅ : Finset V):Set V)ᶜ) :=
    ⟨⟨fun u=>⟨u,by simp⟩,fun u=>u.1,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
   exact Yp.connected_iff.mp B2
  ·
   obtain⟨v,rfl⟩:=Finset.card_eq_one.mp (by omega:X.card=1)
   have Zw:((↑({v}:Finset V):Set V)ᶜ)=({v}ᶜ : Set V):=by ext x;simp
   rw[Zw];exact Wx v
 obtain⟨v,hncut⟩:=kU
 have nY:Nonempty ({v}ᶜ : Set V):=by
  by_contra hno;rw[not_nonempty_iff] at hno
  have Yi:Fintype.card V ≤ 1:=Fintype.card_le_one_iff.mpr fun a b=>by
   have ha:a=v:=by_contra fun h=>hno.false ⟨a,h⟩
   have hb:b=v:=by_contra fun h=>hno.false ⟨b,h⟩
   exact ha.trans hb.symm
  omega
 have:Nonempty ({v}ᶜ : Set V):=nY
 obtain⟨F7⟩:=nY
 let A:Set V:={ x:V | ∃ hx:x≠v,(G.induce ({v}ᶜ : Set V)).Reachable F7 ⟨x,hx⟩ }
 let B:Set V:={ x:V | x≠v ∧ x ∉ A }
 have j2:F7.1 ∈ A:=⟨F7.2,.rfl⟩
 have t6 : ∃ G9:V,G9 ∈ B:=by
  by_contra hno;push Not at hno;apply hncut
  refine⟨fun x y => ?_⟩
  have hx:x.1 ∈ A:=by_contra fun hnx=>hno x.1 ⟨x.2,hnx⟩
  have hy:y.1 ∈ A:=by_contra fun hny=>hno y.1 ⟨y.2,hny⟩
  exact hx.choose_spec.symm.trans hy.choose_spec
 obtain⟨G9,P3⟩:=t6
 have a7 : ∀ x ∈ A,∀ y ∈ B,¬ G.Adj x y:=fun x ⟨hx,hrx⟩ y ⟨hy,hnyA⟩ Wv =>
  hnyA ⟨hy,hrx.trans (Adj.reachable (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from Wv))⟩
 have pM : ∀ (C:Set V) [Fintype (C∪{v}:Set V)] (c:V),c ∈ C → c≠v →
   (∀ p ∈ C,∀ q,q ∉ C → q ∉ ({v}:Set V) → ¬ G.Adj p q) →
   2 ≤ Fintype.card (C∪{v}:Set V) ∧ (G.induce (C∪{v})).Connected:=by
  intro C _ c hcC hcv hsepC
  let S:Set V:=C∪{v}
  have h2:2 ≤ Fintype.card S:=by
   have Ws:(⟨c,Or.inl hcC⟩:S)≠⟨v,Or.inr rfl⟩:=fun h=>hcv (congrArg Subtype.val h)
   have hc:({(⟨c,Or.inl hcC⟩:S),⟨v,Or.inr rfl⟩}:Finset S).card=2:=by
    rw[m8 (by simp[Ws]),Finset.card_singleton]
   have:=Finset.card_le_univ ({(⟨c,Or.inl hcC⟩:S),⟨v,Or.inr rfl⟩}:Finset S);omega
  have:Nonempty S:=⟨⟨v,Or.inr rfl⟩⟩
  have hr : ∀ x:S,(G.induce S).Reachable x ⟨v,Or.inr rfl⟩:=fun x=>by
   obtain⟨z,hz,hrz⟩:=xB G C {v} hsepC x.2 (Set.mem_singleton v)
    (B2.preconnected x.1 v)
   rcases Set.mem_singleton_iff.mp hz with rfl;exact hrz
  exact⟨h2,⟨fun x y=>(hr x).trans (hr y).symm⟩⟩
 let C4:Set V:=A∪{v}
 let F0:Set V:=B∪{v}
 obtain⟨Qe,y7⟩:=pM A F7.1 j2 F7.2
  (fun p hp q hnqA hnqK=>a7 p hp q ⟨by simpa using hnqK,hnqA⟩)
 obtain⟨Dd,mF⟩:=pM B G9 P3 P3.1
  (fun p hp q hnqB hnqK hpq=>a7 q (by_contra fun hnqA=>hnqB ⟨by simpa using hnqK,hnqA⟩) p hp hpq.symm)
 have yE:Fintype.card C4 < Fintype.card V:=kL C4 (b:=G9) (by
  rintro (hbA | hbv);exacts[P3.2 hbA,P3.1 (Set.mem_singleton_iff.mp hbv)])
 have Tl:Fintype.card F0 < Fintype.card V:=kL F0 (b:=F7.1) (by
  rintro (haB | Wq);exacts[haB.2 j2,F7.2 (Set.mem_singleton_iff.mp Wq)])
 obtain⟨A7,_,qh,D7,C7,g3⟩:=ih C4 (G.induce C4) Qe yE y7
  (qa8 (qiq G C4) hwf)
 obtain⟨A8,_,qi,E6,D8,a2⟩:=ih F0 (G.induce F0) Dd Tl mF
  (qa8 (qiq G F0) hwf)
 let D6:qh.Vert:=C7 ⟨v,Or.inr rfl⟩
 let E1:qi.Vert:=D8 ⟨v,Or.inr rfl⟩
 obtain⟨qe,M4⟩ : ∃ qe:A7,qh.src qe=D6:=by
  induction D6 using Quotient.ind with | _ x=>exact⟨x,rfl⟩
 obtain⟨qq,kQ⟩ : ∃ qq:A8,qi.src qq=E1:=by
  induction E1 using Quotient.ind with | _ y=>exact⟨y,rfl⟩
 obtain⟨Xb,zt,ze,_,_,dG,G7,J3,N9,G6,b9⟩ :=
  Pd qh qi qe qq D7 E6
 let M:=B3 qh qi qe qq
 let f:V → M.Vert:=fun x =>
  if hx:x ∈ C4 then zt (C7 ⟨x,hx⟩)
  else ze (D8 ⟨x,Or.inl ⟨fun Yk=>hx (Or.inr Yk),fun yf=>hx (Or.inl yf)⟩⟩)
 have Z3 : ∀ (x:V) (hx:x ∈ C4),f x=zt (C7 ⟨x,hx⟩):=fun x hx=>dif_pos hx
 have V7 : ∀ (x:V) (hx:x ∈ F0),f x=ze (D8 ⟨x,hx⟩):=by
  intro x hx;by_cases Xi:x ∈ C4
  ·
   have Yk:x=v:=by
    rcases Xi with yf | Yk
    · rcases hx with hxB | Yk;exacts[(hxB.2 yf).elim,Set.mem_singleton_iff.mp Yk]
    · exact Set.mem_singleton_iff.mp Yk
   subst x;rw[Z3 v (Or.inr rfl)];change zt D6=ze E1;rw[← M4,← kQ];exact dG
  · exact dif_neg Xi
 have e7 : ∀ {x:V},x ∉ C4 → x ∈ B:=fun hx=>⟨fun h=>hx (Or.inr h),fun h=>hx (Or.inl h)⟩
 have pR : ∀ x y:V,(hx:x ∈ C4) → (hy:y ∈ F0) → f x=f y → x=v ∧ y=v:=by
  intro x y hx hy Wv
  rw[Z3 x hx,V7 y hy] at Wv
  obtain⟨h1,h2⟩:=(G7 _ _).mp Wv
  exact⟨congrArg Subtype.val (C7.injective (h1.trans M4)),
     congrArg Subtype.val (D8.injective (h2.trans kQ))⟩
 have W5:Function.Bijective f:=by
  constructor
  ·
   intro x y Wv
   by_cases Xi:x ∈ C4 <;> by_cases Xu:y ∈ C4
   · rw[Z3 x Xi,Z3 y Xu] at Wv;exact congrArg Subtype.val (C7.injective (zt.injective Wv))
   · obtain⟨Yk,hyv⟩:=pR x y Xi (Or.inl (e7 Xu)) Wv;exact Yk.trans hyv.symm
   · obtain⟨hyv,Yk⟩:=pR y x Xu (Or.inl (e7 Xi)) Wv.symm;exact Yk.trans hyv.symm
   ·
    rw[V7 x (Or.inl (e7 Xi)),V7 y (Or.inl (e7 Xu))] at Wv
    exact congrArg Subtype.val (D8.injective (ze.injective Wv))
  ·
   intro w;rcases J3 w with ⟨u,rfl⟩ | ⟨u,rfl⟩
   · obtain⟨⟨x,hx⟩,rfl⟩:=C7.surjective u;exact⟨x,Z3 x hx⟩
   · obtain⟨⟨x,hx⟩,rfl⟩:=D8.surjective u;exact⟨x,V7 x hx⟩
 have rW : ∀ x y:V,x ∈ C4 → y ∉ C4 → (G.Adj x y ↔ M.graph.Adj (f x) (f y)):=by
  intro x y Xi Xu
  have Zd:y ∈ B:=e7 Xu
  by_cases Yk:x=v
  · subst x;rw[V7 v (Or.inr rfl),V7 y (Or.inl Zd),G6,← a2];rfl
  ·
   rw[Z3 x Xi,V7 y (Or.inl Zd)]
   refine⟨fun h=>(a7 x (Xi.resolve_right Yk) y Zd h).elim,fun h => ?_⟩
   exfalso;refine b9 (C7 ⟨x,Xi⟩) (D8 ⟨y,Or.inl Zd⟩) ?_ ?_ h
   · exact fun Wq=>Yk (congrArg Subtype.val (C7.injective (Wq.trans M4)))
   · exact fun Wq=>Zd.1 (congrArg Subtype.val (D8.injective (Wq.trans kQ)))
 refine⟨A7 ⊕ A8,inferInstance,M,Xb,Equiv.ofBijective f W5,fun x y => ?_⟩
 change G.Adj x y ↔ M.graph.Adj (f x) (f y)
 by_cases Xi:x ∈ C4 <;> by_cases Xu:y ∈ C4
 · rw[Z3 x Xi,Z3 y Xu,N9,← g3];rfl
 · exact rW x y Xi Xu
 · rw[G.adj_comm,M.graph.adj_comm];exact rW y x Xu Xi
 · rw[V7 x (Or.inl (e7 Xi)),V7 y (Or.inl (e7 Xu)),G6,← a2];rfl
lemma Mt {V:Type} [Fintype V] (G:SimpleGraph V)
  (Zp:4 ≤ Fintype.card V) (h2conn:IsKVertexConnected G 2) (kk : ¬ IsKVertexConnected G 3)
  (hwf:zz G)
  (ih : ∀ (W:Type) [Fintype W] (H:SimpleGraph W),
   2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
   ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
    M.qj ∧ ∃ (e:W ≃ M.Vert),∀ u v:W,H.Adj u v ↔ M.graph.Adj (e u) (e v)) :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 have kU : ∃ u v:V,u≠v ∧ ¬ (G.induce (({u,v}:Set V)ᶜ)).Connected:=by
  by_contra Wx;push Not at Wx;apply kk
  refine⟨by omega,fun X hX => ?_⟩
  by_cases ub:X.card < 2
  · exact h2conn.2 X ub
  ·
   obtain⟨u,v,Wz,rfl⟩:=Finset.card_eq_two.mp (by omega:X.card=2)
   have Zw:((↑({u,v}:Finset V):Set V)ᶜ)=(({u,v}:Set V)ᶜ):=by ext x;simp
   rw[Zw];exact Wx u v Wz
 obtain⟨u,v,Wz,hncut⟩:=kU
 let U:Set V:=({u,v}:Set V)ᶜ
 have P5 : ∀ x:V,x ∈ U ↔ x≠u ∧ x≠v:=fun x=>by
  simp[U,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
 have qP:Nonempty U:=by
  by_contra hno;rw[not_nonempty_iff] at hno
  have Wr:(Finset.univ:Finset V) ⊆ {u,v}:=fun x _ => by
   by_cases Yb:x=u
   · simp[Yb]
   ·
    have Yk:x=v:=by_contra fun Yk=>hno.false ⟨x,(P5 x).mpr ⟨Yb,Yk⟩⟩
    simp[Yk]
  have:=(Finset.card_le_card Wr).trans Finset.card_le_two
  rw[Finset.card_univ] at this;omega
 have:Nonempty U:=qP
 obtain⟨F7⟩:=qP
 let A:Set V:={ x:V | ∃ hx:x ∈ U,(G.induce U).Reachable F7 ⟨x,hx⟩ }
 let B:Set V:={ x:V | x ∈ U ∧ x ∉ A }
 have j2:F7.1 ∈ A:=⟨F7.2,.rfl⟩
 have t6 : ∃ G9:V,G9 ∈ B:=by
  by_contra hno;push Not at hno;apply hncut
  refine⟨fun x y => ?_⟩
  have hx:x.1 ∈ A:=by_contra fun hnx=>hno x.1 ⟨x.2,hnx⟩
  have hy:y.1 ∈ A:=by_contra fun hny=>hno y.1 ⟨y.2,hny⟩
  exact hx.choose_spec.symm.trans hy.choose_spec
 obtain⟨G9,P3⟩:=t6
 let Cb:Set V:={ x:V | ∃ hx:x ∈ U,(G.induce U).Reachable ⟨G9,P3.1⟩ ⟨x,hx⟩ }
 have Sl:G9 ∈ Cb:=⟨P3.1,.rfl⟩
 have sR:Cb ⊆ B:=fun x ⟨hxU,hrx⟩ =>
  ⟨hxU,fun ⟨_,hra⟩=>P3.2 ⟨P3.1,hra.trans hrx.symm⟩⟩
 have a7 : ∀ x ∈ A,∀ y ∈ B,¬ G.Adj x y:=fun x ⟨hx,hrx⟩ y ⟨hy,hnyA⟩ Wv =>
  hnyA ⟨hy,hrx.trans (Adj.reachable (show (G.induce U).Adj ⟨x,hx⟩ ⟨y,hy⟩ from Wv))⟩
 have xK : ∀ (C:Set V),C ⊆ U → C.Nonempty →
   (∀ x ∈ C,∀ y ∈ U,y ∉ C → ¬ G.Adj x y) →
   ∀ (t o:V),t≠o → t ∉ U → o ∉ U → (∀ x:V,x≠t → x≠o → x ∈ U) →
   ∃ x ∈ C,G.Adj x t:=by
  intro C hCU ⟨H3,wP⟩ hclopen t o hto htU hoU hmkU
  let So:Set V:=(↑({o}:Finset V):Set V)ᶜ
  have uc:(G.induce So).Connected:=h2conn.2 {o} (by simp)
  have Kt:H3 ∈ So:=by simp only[So,Set.mem_compl_iff,Finset.mem_coe,Finset.mem_singleton];rintro rfl;exact hoU (hCU wP)
  have Ni:t ∈ So:=by simp[So,hto]
  obtain⟨wk⟩:=uc.preconnected ⟨H3,Kt⟩ ⟨t,Ni⟩
  have Me : ∀ {p q:So},(G.induce So).Walk p q → p.1 ∈ C → q.1=t → ∃ x ∈ C,G.Adj x t:=by
   intro p q wk'
   induction wk' with
   | @nil z=>intro hzC hzt;exact (htU (hzt ▸ hCU hzC)).elim
   | @cons p w _ hpw _ ihw =>
    intro hpC hqt
    by_cases hwt:w.1=t
    · exact⟨p.1,hpC,hwt ▸ hpw⟩
    ·
     have uy:w.1 ∈ U:=hmkU w.1 hwt (by simpa[So] using w.2)
     exact ihw (by_contra fun hnwC=>hclopen p.1 hpC w.1 uy hnwC hpw) hqt
  exact Me wk wP rfl
 have vR:u ∉ U:=fun h=>((P5 u).mp h).1 rfl
 have tZ:v ∉ U:=fun h=>((P5 v).mp h).2 rfl
 have nX : ∀ (C:Set V),C ⊆ U → C.Nonempty →
   (∀ x ∈ C,∀ y ∈ U,y ∉ C → ¬ G.Adj x y) →
   (∃ x ∈ C,G.Adj x u) ∧ (∃ x ∈ C,G.Adj x v):=fun C hCU Ws hcl =>
  ⟨xK C hCU Ws hcl u v Wz vR tZ (fun x h1 h2=>(P5 x).mpr ⟨h1,h2⟩),
  xK C hCU Ws hcl v u Wz.symm tZ vR (fun x h1 h2=>(P5 x).mpr ⟨h2,h1⟩)⟩
 obtain⟨⟨xa_u,pL,pY⟩,⟨xa_v,nT,uA⟩⟩ :=
  nX A (fun _ h=>h.1) ⟨F7.1,j2⟩ (fun x hx y hy hny=>a7 x hx y ⟨hy,hny⟩)
 obtain⟨⟨xb_u,xJ,rB⟩,⟨xb_v,uG,sZ⟩⟩ :=
  nX Cb (fun _ h=>h.1) ⟨G9,Sl⟩ (fun x ⟨hxU,hrx⟩ y hyU hny Wv =>
   hny ⟨hyU,hrx.trans (Adj.reachable (show (G.induce U).Adj ⟨x,hxU⟩ ⟨y,hyU⟩ from Wv))⟩)
 have sG : ∀ c5:U,
   (G.induce { x:V | ∃ hx:x ∈ U,(G.induce U).Reachable c5 ⟨x,hx⟩ }).Connected:=by
  intro c5
  let C:={ x:V | ∃ hx:x ∈ U,(G.induce U).Reachable c5 ⟨x,hx⟩ }
  have kX:c5.1 ∈ C:=⟨c5.2,.rfl⟩
  have:Nonempty C:=⟨⟨c5.1,kX⟩⟩
  have hr : ∀ x:C,(G.induce C).Reachable ⟨c5.1,kX⟩ x:=by
   intro x;obtain⟨_,⟨wk⟩⟩:=x.2
   have me : ∀ {p q:U},(G.induce U).Walk p q →
     ∀ (hp:p.1 ∈ C) (hq:q.1 ∈ C),(G.induce C).Reachable ⟨p.1,hp⟩ ⟨q.1,hq⟩:=by
    intro p q wk';induction wk' with
    | @nil _ => intro _ _;exact .rfl
    | @cons p w _ hpw _ ihw =>
     intro hpC hqC
     have uh:w.1 ∈ C:=⟨w.2,hpC.choose_spec.trans (Adj.reachable hpw)⟩
     exact (Adj.reachable (show (G.induce C).Adj ⟨p.1,hpC⟩ ⟨w.1,uh⟩ from hpw)).trans (ihw uh hqC)
   exact me wk kX x.2
  exact⟨fun x y=>(hr x).symm.trans (hr y)⟩
 have tX:(G.induce A).Connected:=sG F7
 have uF:(G.induce Cb).Connected:=sG ⟨G9,P3.1⟩
 have sF:G.Connected:=by
  have:Nonempty V:=⟨u⟩
  let xj:G.induce ((↑(∅ : Finset V):Set V)ᶜ) →g G:=⟨Subtype.val,fun h=>h⟩
  exact⟨fun p q=>Reachable.map xj ((h2conn.2 ∅ (by simp)).preconnected ⟨p,by simp⟩ ⟨q,by simp⟩)⟩
 have mW : ∀ (C R Q:Set V) (H3 m1 xu xv qu qv:V),
   C ⊆ U → R ⊆ C → Q ⊆ U → Disjoint C Q →
   H3 ∈ C → m1 ∈ U → m1 ∉ C →
   (G.induce R).Connected → (G.induce Q).Connected →
   xu ∈ R → G.Adj xu u → xv ∈ R → G.Adj xv v →
   qu ∈ Q → G.Adj qu u → qv ∈ Q → G.Adj qv v →
   (∀ p ∈ C,∀ q,q ∉ C → q ∉ ({u,v}:Set V) → ¬ G.Adj p q) →
   let S:Set V:=C∪{u,v}
   let Yr:S:=⟨u,Or.inr (Or.inl rfl)⟩
   let xf:S:=⟨v,Or.inr (Or.inr rfl)⟩
   let Gp:SimpleGraph S:=G.induce S ⊔ zv Yr xf
   ∃ (Ds:Type) (_ : Fintype Ds) (Ms:DartMap Ds),
    Ms.qj ∧ Ms.zf ∧
    ∃ (es:S ≃ Ms.Vert),∀ a b:S,Gp.Adj a b ↔ Ms.graph.Adj (es a) (es b):=by
  intro C R Q H3 m1 xu xv qu qv hCU hRC hQU hCQ Q1 nK Qv Sa Sx
   hxuR r5 hxvR Fo hquQ Rg hqvQ uY hsepC
  let S:Set V:=C∪{u,v}
  let Yr:S:=⟨u,Or.inr (Or.inl rfl)⟩
  let xf:S:=⟨v,Or.inr (Or.inr rfl)⟩
  let Gp:SimpleGraph S:=G.induce S ⊔ zv Yr xf
  have bC:Yr≠xf:=fun h=>Wz (congrArg Subtype.val h)
  have Pt:(G.induce S).Connected:=by
   have:Nonempty S:=⟨Yr⟩
   let jd:G.induce R →g G.induce S:=⟨fun z=>⟨z.1,Or.inl (hRC z.2)⟩,fun h=>h⟩
   have Eb:(G.induce S).Reachable Yr xf :=
    ((Adj.reachable (show (G.induce S).Adj Yr ⟨xu,Or.inl (hRC hxuR)⟩ from r5.symm)).trans
     (Reachable.map jd (Sa.preconnected ⟨xu,hxuR⟩ ⟨xv,hxvR⟩))).trans
     (Adj.reachable (show (G.induce S).Adj ⟨xv,Or.inl (hRC hxvR)⟩ xf from Fo))
   have hr : ∀ x:S,(G.induce S).Reachable x Yr:=fun x=>by
    obtain⟨z,hz,hrz⟩:=xB G C {u,v} hsepC x.2 (Or.inl rfl)
     (sF.preconnected x.1 u)
    rcases hz with rfl | hzv
    · exact hrz
    · rcases Set.mem_singleton_iff.mp hzv with rfl;exact hrz.trans Eb.symm
   exact⟨fun x y=>(hr x).trans (hr y).symm⟩
  have Ga:IsMinor Gp G:=by
   let Br:S → Set V:=fun x=>if x=Yr then insert u Q else {x.1}
   have Sb:(G.induce (insert u Q)).Connected:=by
    have:Nonempty (insert u Q:Set V):=⟨⟨u,Or.inl rfl⟩⟩
    let jz:G.induce Q →g G.induce (insert u Q):=⟨fun z=>⟨z.1,Or.inr z.2⟩,fun h=>h⟩
    have hr : ∀ z:(insert u Q:Set V),(G.induce (insert u Q)).Reachable ⟨u,Or.inl rfl⟩ z:=by
     intro z;rcases z.2 with Zn | hzQ
     · rw[show z=⟨u,Or.inl rfl⟩ from Subtype.ext Zn]
     ·
      exact (Adj.reachable (show (G.induce (insert u Q)).Adj ⟨u,Or.inl rfl⟩ ⟨qu,Or.inr hquQ⟩ from Rg.symm)).trans
       (Reachable.map jz (Sx.preconnected ⟨qu,hquQ⟩ ⟨z.1,hzQ⟩))
    exact⟨fun a b=>(hr a).symm.trans (hr b)⟩
   have vW : ∀ y:S,y≠Yr → Disjoint (insert u Q) {y.1}:=by
    intro y hy
    rw[Set.disjoint_singleton_right]
    rintro (Zu | hyQ)
    · exact hy (Subtype.ext (show y.1=Yr.1 from Zu))
    ·
     rcases y.2 with vk | (Zu | hyv)
     · exact Set.disjoint_left.mp hCQ vk hyQ
     · exact hy (Subtype.ext Zu)
     · exact ((P5 y.1).mp (hQU hyQ)).2 (Set.mem_singleton_iff.mp hyv)
   refine⟨Br,?_,?_,?_,?_⟩
   · intro x;by_cases hx:x=Yr <;> [exact⟨u,by simp[Br,hx]⟩;exact⟨x.1,by simp[Br,hx]⟩]
   ·
    intro x y Wv
    by_cases hx:x=Yr <;> by_cases hy:y=Yr
    · exact (Wv (hx.trans hy.symm)).elim
    · dsimp only[Br];rw[if_pos hx,if_neg hy];exact vW y hy
    · dsimp only[Br];rw[if_neg hx,if_pos hy];exact (vW x hx).symm
    ·
     dsimp only[Br];rw[if_neg hx,if_neg hy,Set.disjoint_singleton]
     exact fun h=>Wv (Subtype.ext h)
   ·
    intro x;by_cases hx:x=Yr
    · dsimp only[Br];rw[if_pos hx];exact Sb
    ·
     dsimp only[Br];rw[if_neg hx]
     have:Nonempty ({x.1}:Set V):=⟨⟨x.1,rfl⟩⟩
     exact⟨fun a b=>by rw[show a=⟨x.1,rfl⟩ from Subtype.ext a.2,show b=⟨x.1,rfl⟩ from Subtype.ext b.2]⟩
   ·
    intro x y Wv
    rcases Wv with hG | hE
    ·
     refine⟨x.1,?_,y.1,?_,hG⟩
     · by_cases hx:x=Yr <;> simp[Br,Yr,hx]
     · by_cases hy:y=Yr <;> simp[Br,Yr,hy]
    ·
     rcases (qz bC).mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact⟨qv,by simp[Br,hqvQ],v,by dsimp[Br];rw[if_neg bC.symm];rfl,uY⟩
     · exact⟨v,by dsimp[Br];rw[if_neg bC.symm];rfl,qv,by simp[Br,hqvQ],uY.symm⟩
  have Sy:3 ≤ Fintype.card S:=by
   let uu:S:=⟨H3,Or.inl Q1⟩
   have h1:uu≠Yr:=fun h=>((P5 H3).mp (hCU Q1)).1 (congrArg Subtype.val h)
   have h2:uu≠xf:=fun h=>((P5 H3).mp (hCU Q1)).2 (congrArg Subtype.val h)
   have hc:({uu,Yr,xf}:Finset S).card=3:=by
    rw[m8 (by simp[h1,h2]),
      m8 (by simp[bC]),Finset.card_singleton]
   have:=Finset.card_le_univ ({uu,Yr,xf}:Finset S);omega
  have mM:Fintype.card S < Fintype.card V:=kL S (b:=m1) (by
   rintro (hqC | (hqu | hqv))
   · exact Qv hqC
   · exact ((P5 m1).mp nK).1 hqu
   · exact ((P5 m1).mp nK).2 (Set.mem_singleton_iff.mp hqv))
  obtain⟨Go,_,t0,n8,K6,kP⟩:=ih S Gp (by omega) mM
   (Pt.mono le_sup_left) (qa8 Ga hwf)
  have Kq:3 ≤ t0.V:=by rw[DartMap.V,qd,← Fintype.card_congr K6];exact Sy
  obtain⟨Ds,_,Ms,hg0s,hsimps,es,hes⟩:=Triangulate.dB t0 n8 Kq
  exact⟨Ds,inferInstance,Ms,hg0s,hsimps,K6.trans es,fun a b=>(kP a b).trans (hes _ _)⟩
 let C4:Set V:=A∪{u,v}
 let F0:Set V:=B∪{u,v}
 let C0:C4:=⟨u,Or.inr (Or.inl rfl)⟩
 let D6:C4:=⟨v,Or.inr (Or.inr rfl)⟩
 let C6:F0:=⟨u,Or.inr (Or.inl rfl)⟩
 let E1:F0:=⟨v,Or.inr (Or.inr rfl)⟩
 have uU:C0≠D6:=fun h=>Wz (congrArg Subtype.val h)
 have lT:C6≠E1:=fun h=>Wz (congrArg Subtype.val h)
 have d1 : ∀ {x:V},x ∉ C4 → x ∈ B:=fun {x} hx =>
  ⟨(P5 x).mpr ⟨fun h=>hx (Or.inr (Or.inl h)),
   fun h=>hx (Or.inr (Or.inr (Set.mem_singleton_iff.mpr h)))⟩,
  fun yf=>hx (Or.inl yf)⟩
 obtain⟨A7,_,qh,D7,H0,C7,g3⟩:=mW A A Cb F7.1 G9 xa_u xa_v xb_u xb_v
  (fun _ h=>h.1) Set.Subset.rfl (fun _ h=>h.1)
  (Set.disjoint_left.mpr fun _ yf hxCb=>(sR hxCb).2 yf)
  j2 P3.1 P3.2 tX uF pL pY nT uA xJ rB uG sZ
  (fun p hp q hnqA hnqK=>a7 p hp q ⟨hnqK,hnqA⟩)
 obtain⟨A8,_,qi,E6,H7,D8,a2⟩:=mW B Cb A G9 F7.1 xb_u xb_v xa_u xa_v
  (fun _ h=>h.1) sR (fun _ h=>h.1)
  (Set.disjoint_left.mpr fun _ hxB yf=>hxB.2 yf)
  P3 F7.2 (fun h=>h.2 j2) uF tX xJ rB uG sZ pL pY nT uA
  (fun p hp q hnqB hnqK hpq=>a7 q (by_contra fun hnqA=>hnqB ⟨hnqK,hnqA⟩) p hp hpq.symm)
 obtain⟨_,qe,rH,nJ⟩ :=
  (g3 C0 D6).mp (Or.inr ((qz uU).mpr (Or.inl ⟨rfl,rfl⟩)))
 obtain⟨_,qq,hY,fD⟩ :=
  (a2 C6 E1).mp (Or.inr ((qz lT).mpr (Or.inl ⟨rfl,rfl⟩)))
 obtain⟨Rw,zt,ze,aY,eY,G7,J3,N9,G6,b9⟩ :=
  Jo qh qi qe qq D7 H0 E6 H7
 let Mb:=T0 qh qi qe qq
 let fb:V → Mb.Vert:=fun x =>
  if hx:x ∈ C4 then zt (C7 ⟨x,hx⟩) else ze (D8 ⟨x,Or.inl (d1 hx)⟩)
 have W7 : ∀ (x:V) (hx:x ∈ C4),fb x=zt (C7 ⟨x,hx⟩):=fun x hx=>dif_pos hx
 have W8 : ∀ (x:V) (hx:x ∈ F0),fb x=ze (D8 ⟨x,hx⟩):=by
  intro x hx;by_cases Xi:x ∈ C4
  ·
   have Yz:x=u ∨ x=v:=by
    rcases Xi with yf | (Yb | Yk)
    ·
     rcases hx with hxB | (Yb | Yk)
     exacts[(hxB.2 yf).elim,Or.inl Yb,Or.inr (Set.mem_singleton_iff.mp Yk)]
    · exact Or.inl Yb
    · exact Or.inr (Set.mem_singleton_iff.mp Yk)
   rcases Yz with Yb | Yk
   ·
    subst x;rw[W7 u (Or.inr (Or.inl rfl))];change zt (C7 C0)=ze (D8 C6)
    rw[← rH,← hY];exact aY
   ·
    subst x;rw[W7 v (Or.inr (Or.inr (Set.mem_singleton v)))];change zt (C7 D6)=ze (D8 E1)
    rw[← nJ,← fD];exact eY
  · exact dif_neg Xi
 have nN : ∀ x y:V,x ∈ C4 → y ∉ C4 → fb x=fb y → False:=by
  intro x y Xi Xu Wv
  rw[W7 x Xi,W8 y (Or.inl (d1 Xu))] at Wv
  rcases (G7 _ _).mp Wv with ⟨_,h2⟩ | ⟨_,h2⟩
  · exact Xu (Or.inr (Or.inl (congrArg Subtype.val (D8.injective (h2.trans hY)))))
  · exact Xu (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val (D8.injective (h2.trans fD))))))
 have Dq:Function.Bijective fb:=by
  constructor
  ·
   intro x y Wv
   by_cases Xi:x ∈ C4 <;> by_cases Xu:y ∈ C4
   · rw[W7 x Xi,W7 y Xu] at Wv;exact congrArg Subtype.val (C7.injective (zt.injective Wv))
   · exact (nN x y Xi Xu Wv).elim
   · exact (nN y x Xu Xi Wv.symm).elim
   ·
    rw[W8 x (Or.inl (d1 Xi)),W8 y (Or.inl (d1 Xu))] at Wv
    exact congrArg Subtype.val (D8.injective (ze.injective Wv))
  ·
   intro w;rcases J3 w with ⟨p,rfl⟩ | ⟨q,rfl⟩
   · obtain⟨⟨x,hx⟩,rfl⟩:=C7.surjective p;exact⟨x,W7 x hx⟩
   · obtain⟨⟨x,hx⟩,rfl⟩:=D8.surjective q;exact⟨x,W8 x hx⟩
 let eb:V ≃ Mb.Vert:=Equiv.ofBijective fb Dq
 have qU : ∀ x y:V,x ∈ C4 → y ∉ C4 →
   ((G ⊔ zv u v).Adj x y ↔ Mb.graph.Adj (fb x) (fb y)):=by
  intro x y Xi Xu
  have Zd:y ∈ B:=d1 Xu
  by_cases Yz:x=u ∨ x=v
  ·
   have Yj:x ∈ F0:=Yz.elim (fun h=>Or.inr (Or.inl h))
    (fun h=>Or.inr (Or.inr (Set.mem_singleton_iff.mpr h)))
   rw[W8 x Yj,W8 y (Or.inl Zd),G6,← a2]
   change (G.Adj x y ∨ (zv u v).Adj x y) ↔
    (G.Adj x y ∨ (zv C6 E1).Adj ⟨x,Yj⟩ ⟨y,Or.inl Zd⟩)
   rw[qz Wz,qz lT]
   simp[Subtype.ext_iff,C6,E1]
  ·
   push Not at Yz
   have yf:x ∈ A:=Xi.resolve_right (by simpa[Set.mem_insert_iff,Set.mem_singleton_iff] using Yz)
   rw[W7 x Xi,W8 y (Or.inl Zd)]
   constructor
   ·
    rintro (hG | hE)
    · exact (a7 x yf y Zd hG).elim
    ·
     rcases (qz Wz).mp hE with ⟨h1,_⟩ | ⟨h1,_⟩
     exacts[(Yz.1 h1).elim,(Yz.2 h1).elim]
   ·
    intro hM;exfalso
    refine b9 (C7 ⟨x,Xi⟩) (D8 ⟨y,Or.inl Zd⟩) ?_ ?_ ?_ ?_ hM
    · exact fun h=>Yz.1 (congrArg Subtype.val (C7.injective (h.trans rH)))
    · exact fun h=>Yz.2 (congrArg Subtype.val (C7.injective (h.trans nJ)))
    · exact fun h=>((P5 y).mp Zd.1).1 (congrArg Subtype.val (D8.injective (h.trans hY)))
    · exact fun h=>((P5 y).mp Zd.1).2 (congrArg Subtype.val (D8.injective (h.trans fD)))
 have Jz : ∀ x y:V,(G ⊔ zv u v).Adj x y ↔ Mb.graph.Adj (eb x) (eb y):=by
  intro x y
  change (G ⊔ zv u v).Adj x y ↔ Mb.graph.Adj (fb x) (fb y)
  by_cases Xi:x ∈ C4 <;> by_cases Xu:y ∈ C4
  ·
   rw[W7 x Xi,W7 y Xu,N9,← g3]
   change (G.Adj x y ∨ (zv u v).Adj x y) ↔
    (G.Adj x y ∨ (zv C0 D6).Adj ⟨x,Xi⟩ ⟨y,Xu⟩)
   rw[qz Wz,qz uU];simp[Subtype.ext_iff,C0,D6]
  · exact qU x y Xi Xu
  · rw[(G ⊔ zv u v).adj_comm,Mb.graph.adj_comm];exact qU y x Xu Xi
  ·
   have Yj:x ∈ F0:=Or.inl (d1 Xi)
   have yv:y ∈ F0:=Or.inl (d1 Xu)
   rw[W8 x Yj,W8 y yv,G6,← a2]
   change (G.Adj x y ∨ (zv u v).Adj x y) ↔
    (G.Adj x y ∨ (zv C6 E1).Adj ⟨x,Yj⟩ ⟨y,yv⟩)
   rw[qz Wz,qz lT];simp[Subtype.ext_iff,C6,E1]
 have pk:3 ≤ Mb.V:=by rw[DartMap.V,qd,← Fintype.card_congr eb];omega
 obtain⟨Ds,_,Ms,uV,Fz,es,hes⟩:=Triangulate.dB Mb Rw pk
 let K8:V ≃ Ms.Vert:=eb.trans es
 have dM : ∀ x y:V,(G ⊔ zv u v).Adj x y ↔ Ms.graph.Adj (K8 x) (K8 y) :=
  fun x y=>(Jz x y).trans (hes _ _)
 by_cases cE:G.Adj u v
 ·
  refine⟨Ds,inferInstance,Ms,uV,K8,fun x y => ?_⟩
  rw[← dM];refine⟨Or.inl,fun h => ?_⟩
  rcases h with hG | hE
  · exact hG
  · rcases (qz Wz).mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exacts[cE,cE.symm]
 ·
  obtain⟨_,d_uv,vZ,sA⟩ :=
   (dM u v).mp (Or.inr ((qz Wz).mpr (Or.inl ⟨rfl,rfl⟩)))
  have nt:3 ≤ Ms.V:=by rw[DartMap.V,qd,← Fintype.card_congr K8];omega
  have uN : ∀ x y:V,G.Adj x y ↔
    (G ⊔ zv u v).Adj x y ∧ ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u)):=by
   intro x y
   change G.Adj x y ↔ (G.Adj x y ∨ (zv u v).Adj x y) ∧ _
   rw[qz Wz]
   exact⟨fun hG=>⟨Or.inl hG,by rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩);exacts[cE hG,cE hG.symm]⟩,
      fun ⟨h,Xx⟩=>h.resolve_right Xx⟩
  have Kw:G ≃g (Ms.graph \ zv (Ms.src d_uv) (Ms.dst d_uv)) :=
   ⟨K8,fun {x y}=>by
    rw[SimpleGraph.sdiff_adj,← dM,vZ,sA,
     qz (K8.injective.ne Wz),
     K8.injective.eq_iff,K8.injective.eq_iff,K8.injective.eq_iff,K8.injective.eq_iff]
    exact (uN x y).symm⟩
  obtain⟨Qp,_,ι_f,_,Nd⟩ :=
   Ms.Ly d_uv uV Fz nt (Kw.connected_iff.mp sF)
  refine⟨_,inferInstance,Ms.qw d_uv,Qp,K8.trans ι_f.symm,fun x y => ?_⟩
  change G.Adj x y ↔ (Ms.qw d_uv).graph.Adj (ι_f.symm (K8 x)) (ι_f.symm (K8 y))
  rw[Nd,ι_f.apply_symm_apply,ι_f.apply_symm_apply,← dM,vZ,sA,
   ne_eq,Sym2.eq_iff,K8.injective.eq_iff,K8.injective.eq_iff,
   K8.injective.eq_iff,K8.injective.eq_iff]
  exact uN x y
end
end A6
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
def zd {V:Type} (x y:V) (Wv:x≠y) (v:V):{ u:V // u≠y } :=
 if hv:v=y then ⟨x,Wv⟩ else ⟨v,hv⟩
def W3 {V:Type} (G:SimpleGraph V) (x y:V) (hadj:G.Adj x y) :
  SimpleGraph { u:V // u≠y } where
 Adj a b:=a≠b ∧ ∃ u w:V,zd x y hadj.ne u=a ∧ zd x y hadj.ne w=b ∧ G.Adj u w
 symm:=⟨fun _ _ ⟨Ws,u,w,hu,hw,h⟩=>⟨Ws.symm,w,u,hw,hu,h.symm⟩⟩
 loopless:=⟨fun _ ⟨Ws,_⟩=>Ws rfl⟩
lemma Rz {V:Type} (G:SimpleGraph V) (x y:V) (hadj:G.Adj x y) :
  IsMinor (W3 G x y hadj) G:=by
 let π := zd x y hadj.ne
 let B:{ u:V // u≠y } → Set V:=fun a=>{ v:V | π v=a }
 have p8 : ∀ a:{ u:V // u≠y },π a.1=a:=fun a=>by
  dsimp[π,zd];rw[dif_neg a.2]
 have Ut : π y=⟨x,hadj.ne⟩:=by dsimp[π,zd];rw[dif_pos rfl]
 refine⟨B,fun a=>⟨a.1,p8 a⟩,?_,?_,?_⟩
 ·
  intro a b Wu
  rw[Set.disjoint_left]
  intro v hva hvb
  exact Wu (hva.symm.trans hvb)
 ·
  intro a
  have:Nonempty (B a):=⟨⟨a.1,p8 a⟩⟩
  refine⟨fun p q => ?_⟩
  have hp:p.1=a.1 ∨ (a=⟨x,hadj.ne⟩ ∧ p.1=y):=by
   have hm : π p.1=a:=p.2
   dsimp[π,zd] at hm
   by_cases Yq:p.1=y
   · rw[dif_pos Yq] at hm;exact Or.inr ⟨hm.symm,Yq⟩
   · rw[dif_neg Yq] at hm;exact Or.inl (congrArg Subtype.val hm)
  have hq:q.1=a.1 ∨ (a=⟨x,hadj.ne⟩ ∧ q.1=y):=by
   have hm : π q.1=a:=q.2
   dsimp[π,zd] at hm
   by_cases Zg:q.1=y
   · rw[dif_pos Zg] at hm;exact Or.inr ⟨hm.symm,Zg⟩
   · rw[dif_neg Zg] at hm;exact Or.inl (congrArg Subtype.val hm)
  have pC : ∀ r:B a,r.1=a.1 ∨ (a=⟨x,hadj.ne⟩ ∧ r.1=y) →
    (G.induce (B a)).Reachable ⟨a.1,p8 a⟩ r:=by
   intro r hr
   rcases hr with hra | ⟨w9,hry⟩
   · have:r=⟨a.1,p8 a⟩:=Subtype.ext hra;rw[this]
   ·
    have Rk:(G.induce (B a)).Adj ⟨a.1,p8 a⟩ r:=by
     change G.Adj a.1 r.1
     rw[congrArg Subtype.val w9,hry];exact hadj
    exact Rk.reachable
  exact (pC p hp).symm.trans (pC q hq)
 ·
  rintro a b ⟨_,u,w,hu,hw,huw⟩
  exact⟨u,hu,w,hw,huw⟩
private def p9 {V:Type} [Fintype V] (G:SimpleGraph V)
  (x y z:V) (C:Finset V):Prop :=
 G.Adj x y ∧ z≠x ∧ z≠y ∧
 C.Nonempty ∧
 (∀ u ∈ C,u≠x ∧ u≠y ∧ u≠z) ∧
 (G.induce (C:Set V)).Connected ∧
 (∀ u ∈ C,∀ w,w ∉ C → w≠x → w≠y → w≠z → ¬ G.Adj u w) ∧
 ∃ d:V,d ∉ C ∧ d≠x ∧ d≠y ∧ d≠z
theorem Mf {V:Type} [Fintype V] (G:SimpleGraph V)
  (hV5:5 ≤ Fintype.card V) (h3conn:IsKVertexConnected G 3) :
  ∃ (x y:V) (hadj:G.Adj x y),IsKVertexConnected (W3 G x y hadj) 3:=by
 by_contra uP
 push Not at uP
 have wR : ∀ (x y:V),G.Adj x y →
   ∃ z:V,z≠x ∧ z≠y ∧ ∃ C:Finset V,p9 G x y z C:=by
  intro x y Wv
  have Fs:Fintype.card { u:V // u≠y }=Fintype.card V - 1:=by
   have hc:=Finset.card_erase_of_mem (Finset.mem_univ y)
   rw[Finset.card_univ] at hc
   have hf:Fintype.card { u:V // u≠y }=(Finset.univ.erase y).card:=by
    rw[Fintype.card_subtype]
    congr 1;ext u;simp[and_comm]
   omega
  let H:=W3 G x y Wv
  let π := zd x y Wv.ne
  let x' : { u:V // u≠y }:=⟨x,Wv.ne⟩
  have kk:=uP x y Wv
  have Kg : ∃ X' : Finset { u:V // u≠y },X'.card < 3 ∧
    ¬ (H.induce ((X' : Set { u:V // u≠y })ᶜ)).Connected:=by
   by_contra Wx;push Not at Wx
   exact kk ⟨by omega,Wx⟩
  obtain⟨X',hX'lt,hnconn'⟩:=Kg
  have rZ:x' ∈ X' := by
   by_contra jE
   let X:Finset V:=X'.image Subtype.val
   have Mn:X.card < 3:=by
    rw[Finset.card_image_of_injective _ Subtype.val_injective];exact hX'lt
   have rj:x ∉ X:=by
    simp only[X,Finset.mem_image]
    rintro⟨u,hu,Yy⟩
    have yp : u=x' := Subtype.ext Yy
    exact jE (yp ▸ hu)
   have rv:y ∉ X:=by
    simp only[X,Finset.mem_image]
    rintro⟨u,_,huy⟩;exact u.2 huy
   have nq:=h3conn.2 X Mn
   apply hnconn'
   have Z9 : ∀ v:V,v ∉ X → π v ∉ X' := by
    intro v hv hπ
    dsimp[π,zd] at hπ
    split_ifs at hπ with wf
    · exact jE hπ
    · exact hv (Finset.mem_image.mpr ⟨⟨v,wf⟩,hπ,rfl⟩)
   let vn : Set { u:V // u≠y }:=(X' : Set { u:V // u≠y })ᶜ
   have:Nonempty vn := ⟨⟨x',jE⟩⟩
   refine⟨fun a b => ?_⟩
   have nk:a.1.1 ∉ X:=fun h=>a.2 (by
    rcases Finset.mem_image.mp h with ⟨u,hu,F8⟩
    exact Subtype.ext F8 ▸ hu)
   have nn:b.1.1 ∉ X:=fun h=>b.2 (by
    rcases Finset.mem_image.mp h with ⟨u,hu,F8⟩
    exact Subtype.ext F8 ▸ hu)
   obtain⟨wk⟩:=nq.preconnected ⟨a.1.1,nk⟩ ⟨b.1.1,nn⟩
   have Np : ∀ {p q : ↑((X:Set V)ᶜ)},(G.induce ((X:Set V)ᶜ)).Walk p q →
     (H.induce vn).Reachable
      ⟨π p.1,Z9 p.1 p.2⟩ ⟨π q.1,Z9 q.1 q.2⟩:=by
    intro p q wk'
    induction wk' with
    | @nil _ => exact .rfl
    | @cons p w _ hpw _ ihw =>
     by_cases Wq : π p.1 = π w.1
     ·
      have Wr:(⟨π p.1,Z9 p.1 p.2⟩:vn)=⟨π w.1,Z9 w.1 w.2⟩ :=
       Subtype.ext Wq
      rw[Wr];exact ihw
     ·
      have fF:(H.induce vn).Adj ⟨π p.1,Z9 p.1 p.2⟩ ⟨π w.1,Z9 w.1 w.2⟩ :=
       ⟨Wq,p.1,w.1,rfl,rfl,hpw⟩
      exact fF.reachable.trans ihw
   have hr:=Np wk
   have Fi:(⟨π a.1.1,Z9 a.1.1 nk⟩:vn)=a:=by
    apply Subtype.ext;dsimp[π,zd];rw[dif_neg a.1.2]
   have Nf:(⟨π b.1.1,Z9 b.1.1 nn⟩:vn)=b:=by
    apply Subtype.ext;dsimp[π,zd];rw[dif_neg b.1.2]
   rwa[Fi,Nf] at hr
  have Ba : ∃ z' ∈ X',z' ≠ x' := by
   by_contra Wx;push Not at Wx
   have Gn:X' = {x'}:=by
    ext u;simp only[Finset.mem_singleton]
    exact⟨Wx u,fun h=>h ▸ rZ⟩
   subst Gn
   have xc:=h3conn.2 {x,y} (by
    have:=Finset.card_le_two (a:=x) (b:=y);omega)
   apply hnconn'
   let Yp:G.induce ((↑({x,y}:Finset V):Set V)ᶜ) ≃g
     H.induce ((↑({x'}:Finset { u:V // u≠y }):Set _)ᶜ) :=
    {
     toFun:=fun u=>⟨⟨u.1,fun h=>u.2 (by simp[h])⟩,by
      simp only[Finset.coe_singleton,Set.mem_compl_iff,Set.mem_singleton_iff]
      intro h
      have Yy:u.1=x:=congrArg Subtype.val h
      exact u.2 (by simp[Yy])⟩
     invFun:=fun v=>⟨v.1.1,by
      simp only[Finset.coe_insert,Finset.coe_singleton,Set.mem_compl_iff,
       Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      refine⟨fun h => ?_,v.1.2⟩
      have yt : v.1=x' := Subtype.ext h
      exact v.2 (by simp[yt])⟩
     left_inv:=fun _ => rfl
     right_inv:=fun _ => rfl
     map_rel_iff' := fun {a b}=>by
      change H.Adj ⟨a.1,_⟩ ⟨b.1,_⟩ ↔ G.Adj a.1 b.1
      constructor
      ·
       rintro⟨_,u,w,hu,hw,huw⟩
       have yg:u=a.1:=by
        dsimp[zd] at hu
        split_ifs at hu with huy
        ·
         exfalso
         have yo:x=a.1:=congrArg Subtype.val hu
         exact a.2 (by simp[← yo])
        · exact congrArg Subtype.val hu
       have vw:w=b.1:=by
        dsimp[zd] at hw
        split_ifs at hw with ul
        ·
         exfalso
         have wc:x=b.1:=congrArg Subtype.val hw
         exact b.2 (by simp[← wc])
        · exact congrArg Subtype.val hw
       rwa[yg,vw] at huw
      ·
       intro Wu
       refine⟨fun h=>(show G.Adj a.1 b.1 from Wu).ne (Subtype.mk.inj h),a.1,b.1,?_,?_,Wu⟩
       · dsimp[zd];rw[dif_neg (fun h=>a.2 (by simp[h]))]
       · dsimp[zd];rw[dif_neg (fun h=>b.2 (by simp[h]))] }
   exact Yp.connected_iff.mp xc
  obtain⟨z',hz'X',hz'ne⟩:=Ba
  have Ho:X' = {x',z'}:=by
   have Wr:({x',z'}:Finset _) ⊆ X' := by
    intro u hu;rcases Finset.mem_insert.mp hu with rfl | hu
    · exact rZ
    · exact Finset.mem_singleton.mp hu ▸ hz'X'
   have xc:({x',z'}:Finset _).card=2:=by
    rw[m8 (by simp[hz'ne.symm]),Finset.card_singleton]
   exact (Finset.eq_of_subset_of_card_le Wr (by omega)).symm
  let z:=z'.1
  have ut:z≠x:=fun h=>hz'ne (Subtype.ext h)
  have kc:z≠y:=z'.2
  let U3:Set V:=({x,y,z}:Set V)ᶜ
  have S7 : ∀ v:V,v ∈ U3 ↔ v≠x ∧ v≠y ∧ v≠z:=fun v=>by
   simp[U3,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
  have Hh : ¬ (G.induce U3).Connected:=by
   intro jh
   apply hnconn'
   rw[Ho]
   let Yp:G.induce U3 ≃g H.induce ((↑({x',z'}:Finset _):Set _)ᶜ) :=
    {
     toFun:=fun u=>⟨⟨u.1,((S7 u.1).mp u.2).2.1⟩,by
      simp only[Finset.coe_insert,Finset.coe_singleton,Set.mem_compl_iff,
       Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      exact⟨fun h=>((S7 u.1).mp u.2).1 (congrArg Subtype.val h),
         fun h=>((S7 u.1).mp u.2).2.2 (congrArg Subtype.val h)⟩⟩
     invFun:=fun v=>⟨v.1.1,(S7 v.1.1).mpr
      ⟨fun h=>v.2 (by have yt : v.1=x' := Subtype.ext h;simp[yt]),
      v.1.2,
      fun h=>v.2 (by have ma : v.1=z' := Subtype.ext h;simp[ma])⟩⟩
     left_inv:=fun _ => rfl
     right_inv:=fun _ => rfl
     map_rel_iff' := fun {a b}=>by
      change H.Adj ⟨a.1,_⟩ ⟨b.1,_⟩ ↔ G.Adj a.1 b.1
      constructor
      ·
       rintro⟨_,u,w,hu,hw,huw⟩
       have yg:u=a.1:=by
        dsimp[zd] at hu
        split_ifs at hu with huy
        · exact (((S7 a.1).mp a.2).1 (congrArg Subtype.val hu).symm).elim
        · exact congrArg Subtype.val hu
       have vw:w=b.1:=by
        dsimp[zd] at hw
        split_ifs at hw with ul
        · exact (((S7 b.1).mp b.2).1 (congrArg Subtype.val hw).symm).elim
        · exact congrArg Subtype.val hw
       rwa[yg,vw] at huw
      ·
       intro Wu
       refine⟨fun h=>(show G.Adj a.1 b.1 from Wu).ne (Subtype.mk.inj h),a.1,b.1,?_,?_,Wu⟩
       · dsimp[zd];rw[dif_neg ((S7 a.1).mp a.2).2.1]
       · dsimp[zd];rw[dif_neg ((S7 b.1).mp b.2).2.1] }
   exact Yp.connected_iff.mp jh
  have Qg:Nonempty U3:=by
   have yb : ∃ u:V,u ∉ ({x,y,z}:Finset V):=by
    by_contra Wx;push Not at Wx
    have xk:Fintype.card V ≤ 3:=by
     have Wr:(Finset.univ:Finset V) ⊆ {x,y,z}:=fun u _ => Wx u
     have jh:({x,y,z}:Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
     exact (Finset.card_le_card Wr).trans jh
    omega
   obtain⟨u,hu⟩:=yb
   exact⟨⟨u,by simpa[U3] using hu⟩⟩
  obtain⟨H3⟩:=Qg
  let C:Finset V:=Finset.univ.filter fun u:V =>
   ∃ hu:u ∈ U3,(G.induce U3).Reachable H3 ⟨u,hu⟩
  have Q1:H3.1 ∈ C:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,H3.2,.rfl⟩
  have Fw : ∃ d:U3,d.1 ∉ C:=by
   by_contra Wx;push Not at Wx
   apply Hh
   have:Nonempty U3:=⟨H3⟩
   refine⟨fun a b => ?_⟩
   obtain⟨_,_,hra⟩:=Finset.mem_filter.mp (Wx a)
   obtain⟨_,_,hrb⟩:=Finset.mem_filter.mp (Wx b)
   exact hra.symm.trans hrb
  obtain⟨qk,c0⟩:=Fw
  refine⟨z,ut,kc,C,Wv,ut,kc,⟨H3.1,Q1⟩,?_,?_,?_,
   ⟨qk.1,c0,(S7 qk.1).mp qk.2⟩⟩
  ·
   intro u hu
   obtain⟨_,huU,_⟩:=Finset.mem_filter.mp hu
   exact (S7 u).mp huU
  ·
   have:Nonempty (C:Set V):=⟨⟨H3.1,Q1⟩⟩
   have hr : ∀ p:(C:Set V),(G.induce (C:Set V)).Reachable ⟨H3.1,Q1⟩ p:=by
    intro p
    obtain⟨_,hpU,⟨wk⟩⟩:=Finset.mem_filter.mp p.2
    have yV : ∀ {a b:U3},(G.induce U3).Walk a b →
      ∀ (ha:a.1 ∈ C) (hb:b.1 ∈ C),(G.induce (C:Set V)).Reachable ⟨a.1,ha⟩ ⟨b.1,hb⟩:=by
     intro a b wk'
     induction wk' with
     | @nil _ => intro _ _;exact .rfl
     | @cons a b _ Wu _ ihw =>
      intro haC hbC
      obtain⟨_,_,hra⟩:=Finset.mem_filter.mp haC
      have x3:b.1 ∈ C:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.2,
       hra.trans (SimpleGraph.Adj.reachable Wu)⟩
      exact (SimpleGraph.Adj.reachable
       (show (G.induce (C:Set V)).Adj ⟨a.1,haC⟩ ⟨b.1,x3⟩ from Wu)).trans
       (ihw x3 hbC)
    exact yV wk Q1 p.2
   exact⟨fun a b=>(hr a).symm.trans (hr b)⟩
  ·
   intro u hu w hnw hwx ul hwz huw
   obtain⟨_,huU,hru⟩:=Finset.mem_filter.mp hu
   have uy:w ∈ U3:=(S7 w).mpr ⟨hwx,ul,hwz⟩
   exact hnw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,uy,
    hru.trans (SimpleGraph.Adj.reachable (show (G.induce U3).Adj ⟨u,huU⟩ ⟨w,uy⟩ from huw))⟩)
 have kH : ∃ m : ℕ,∃ x y z:V,∃ C:Finset V,C.card=m ∧ p9 G x y z C:=by
  have vr:=h3conn.2 ∅ (by simp)
  have Pw : ∃ u v:V,u≠v:=by
   obtain⟨u⟩:Nonempty V:=Fintype.card_pos_iff.mp (by omega)
   have jH : ∃ v:V,v≠u:=by
    by_contra Wx;push Not at Wx
    have:Fintype.card V ≤ 1:=Fintype.card_le_one_iff.mpr (fun a b=>(Wx a).trans (Wx b).symm)
    omega
   obtain⟨v,hv⟩:=jH
   exact⟨u,v,hv.symm⟩
  obtain⟨u,v,Wz⟩:=Pw
  obtain⟨wk⟩:=vr.preconnected ⟨u,by simp⟩ ⟨v,by simp⟩
  cases wk with
  | nil=>exact (Wz rfl).elim
  | @cons _ w _ hadj _ =>
   obtain⟨z,_,_,C,Yw⟩:=wR u w.1 hadj
   exact⟨C.card,u,w.1,z,C,rfl,Yw⟩
 let m:=Nat.find kH
 obtain⟨x,y,z,C,rJ,Wv,ut,kc,yX,bU,Vl,vT,qk,Tk,Fg,Bl,Wn⟩ :=
  Nat.find_spec kH
 have Xw : ∀ x' y' z' (C' : Finset V),p9 G x' y' z' C' → m ≤ C'.card :=
  fun x' y' z' C' h=>Nat.find_min' kH ⟨x',y',z',C',rfl,h⟩
 have Lc : ∃ v ∈ C,G.Adj z v:=by
  by_contra pZ;push Not at pZ
  obtain⟨H3,Q1⟩:=yX
  have xc:=h3conn.2 {x,y} (by have:=Finset.card_le_two (a:=x) (b:=y);omega)
  have Ph:H3 ∈ ((↑({x,y}:Finset V):Set V)ᶜ):=by
   simp[(bU H3 Q1).1,(bU H3 Q1).2.1]
  have Fm:qk ∈ ((↑({x,y}:Finset V):Set V)ᶜ):=by simp[Fg,Bl]
  obtain⟨wk⟩:=xc.preconnected ⟨H3,Ph⟩ ⟨qk,Fm⟩
  have Nu : ∀ {p q : ↑((↑({x,y}:Finset V):Set V)ᶜ)},
    (G.induce ((↑({x,y}:Finset V):Set V)ᶜ)).Walk p q → p.1 ∈ C → q.1 ∈ C:=by
   intro p q wk'
   induction wk' with
   | @nil _ => exact id
   | @cons p q' _ hpq _ ihw =>
    intro hpC
    by_cases hqC:q'.1 ∈ C
    · exact ihw hqC
    ·
     exfalso
     by_cases hqz:q'.1=z
     ·
      have wi:G.Adj p.1 z:=hqz ▸ (show G.Adj p.1 q'.1 from hpq)
      exact pZ p.1 hpC wi.symm
     ·
      have Zm:q'.1≠x:=by
       intro h;exact q'.2 (by simp[h])
      have Zg:q'.1≠y:=by
       intro h;exact q'.2 (by simp[h])
      exact vT p.1 hpC q'.1 hqC Zm Zg hqz hpq
  exact Tk (Nu wk Q1)
 obtain⟨v,xy,hzv⟩:=Lc
 obtain⟨w,hwz,xz,J9,_,_,_,⟨Q4,Hv⟩,xF,Aj,dQ,
  H9,uJ,vB,uZ,vC⟩:=wR z v hzv
 let K0:Set V:={ u:V | u ∉ C ∧ u≠z ∧ u≠w }
 have mS : ∀ u ∈ K0,u≠z ∧ u≠v ∧ u≠w:=fun u ⟨hnotC,huz,huw⟩ =>
  ⟨huz,fun Wz=>hnotC (Wz ▸ xy),huw⟩
 have Pf : ∃ H4:V,(H4=x ∨ H4=y) ∧ H4≠w:=by
  by_cases hxw:x=w
  · exact⟨y,Or.inr rfl,fun hyw=>Wv.ne (hxw.trans hyw.symm)⟩
  · exact⟨x,Or.inl rfl,hxw⟩
 obtain⟨H4,lZ,wH⟩:=Pf
 have V4:H4 ∈ K0:=by
  rcases lZ with rfl | rfl
  · exact⟨fun h=>(bU H4 h).1 rfl,ut.symm,wH⟩
  · exact⟨fun h=>(bU H4 h).2.1 rfl,kc.symm,wH⟩
 have fX : ∀ u:V,(u=x ∨ u=y) → (huS:u ∈ K0) →
   (G.induce K0).Reachable ⟨u,huS⟩ ⟨H4,V4⟩:=by
  intro u Ce huS
  by_cases huy0:u=H4
  · have:(⟨u,huS⟩:K0)=⟨H4,V4⟩:=Subtype.ext huy0;rw[this]
  ·
   have Lu:G.Adj u H4:=by
    rcases Ce with rfl | rfl <;> rcases lZ with rfl | rfl
    · exact (huy0 rfl).elim
    · exact Wv
    · exact Wv.symm
    · exact (huy0 rfl).elim
   exact SimpleGraph.Adj.reachable (show (G.induce K0).Adj ⟨u,huS⟩ ⟨H4,V4⟩ from Lu)
 have bQ : ∀ u:K0,(G.induce K0).Reachable u ⟨H4,V4⟩:=by
  intro u
  by_cases huxy:u.1=x ∨ u.1=y
  · exact fX u.1 huxy u.2
  ·
   have Tb:=h3conn.2 {z,w} (by have:=Finset.card_le_two (a:=z) (b:=w);omega)
   have Kj:u.1 ∈ ((↑({z,w}:Finset V):Set V)ᶜ):=by
    simp[u.2.2.1,u.2.2.2]
   have Mz:H4 ∈ ((↑({z,w}:Finset V):Set V)ᶜ):=by
    simp[V4.2.1,V4.2.2]
   obtain⟨wk⟩:=Tb.preconnected ⟨u.1,Kj⟩ ⟨H4,Mz⟩
   have Nw : ∀ {p q : ↑((↑({z,w}:Finset V):Set V)ᶜ)},
     (G.induce ((↑({z,w}:Finset V):Set V)ᶜ)).Walk p q →
     p.1 ∉ C → (q.1=x ∨ q.1=y) →
     ∀ (hpS:p.1 ∈ K0),(G.induce K0).Reachable ⟨p.1,hpS⟩ ⟨H4,V4⟩:=by
    intro p q wk'
    induction wk' with
    | @nil r=>intro _ hrxy kf;exact fX r.1 hrxy kf
    | @cons p r _ yj _ ihw =>
     intro hpnotC hqxy hpS
     by_cases pxy:p.1=x ∨ p.1=y
     · exact fX p.1 pxy hpS
     ·
      push Not at pxy
      have ur:r.1≠z ∧ r.1≠w:=by
       simpa[Finset.mem_insert,Finset.mem_singleton,not_or] using r.2
      have rC:r.1 ∉ C:=fun hrC =>
       vT r.1 hrC p.1 hpnotC pxy.1 pxy.2 hpS.2.1 yj.symm
      have kf:r.1 ∈ K0:=⟨rC,ur.1,ur.2⟩
      exact (SimpleGraph.Adj.reachable
       (show (G.induce K0).Adj ⟨p.1,hpS⟩ ⟨r.1,kf⟩ from yj)).trans
       (ihw rC hqxy kf)
   exact Nw wk u.2.1 lZ u.2
 have zJ:(∀ u ∈ K0,u ∈ J9) ∨ (∀ u ∈ K0,u ∉ J9):=by
  by_cases tY:H4 ∈ J9
  ·
   left
   intro u huS
   obtain⟨wk⟩:=(bQ ⟨u,huS⟩).symm
   have lD : ∀ {p q:K0},(G.induce K0).Walk p q → p.1 ∈ J9 → q.1 ∈ J9:=by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons p r _ yj _ ihw =>
     intro yk
     by_cases Ys:r.1 ∈ J9
     · exact ihw Ys
     ·
      obtain⟨hrz,hrv,hrw⟩:=mS r.1 r.2
      exact (dQ p.1 yk r.1 Ys hrz hrv hrw yj).elim
   exact lD wk tY
  ·
   right
   intro u huS yz
   obtain⟨wk⟩:=bQ ⟨u,huS⟩
   have lD : ∀ {p q:K0},(G.induce K0).Walk p q → p.1 ∈ J9 → q.1 ∈ J9:=by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons p r _ yj _ ihw =>
     intro yk
     by_cases Ys:r.1 ∈ J9
     · exact ihw Ys
     ·
      obtain⟨hrz,hrv,hrw⟩:=mS r.1 r.2
      exact (dQ p.1 yk r.1 Ys hrz hrv hrw yj).elim
   exact tY (lD wk yz)
 rcases zJ with qW | e5
 ·
  let U' : Set V:=({z,v,w}:Set V)ᶜ
  have x1 : ∀ u:V,u ∈ U' ↔ u≠z ∧ u≠v ∧ u≠w:=fun u=>by
   simp[U',Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
  have xE:H9 ∈ U' := (x1 H9).mpr ⟨vB,uZ,vC⟩
  let M8:Finset V:=Finset.univ.filter fun u:V =>
   ∃ hu:u ∈ U',(G.induce U').Reachable ⟨H9,xE⟩ ⟨u,hu⟩
  have cX:H9 ∈ M8:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,xE,.rfl⟩
  have vK : ∀ u ∈ M8,u ∉ J9:=by
   intro u hu yz
   obtain⟨_,huU',⟨wk⟩⟩:=Finset.mem_filter.mp hu
   have Rp : ∀ {p q:U'},(G.induce U').Walk p q → q.1 ∈ J9 → p.1 ∈ J9:=by
    intro p q wk'
    induction wk' with
    | @nil _ => exact id
    | @cons p r _ yj _ ihw =>
     intro hq1
     have Ys:r.1 ∈ J9:=ihw hq1
     by_cases yk:p.1 ∈ J9
     · exact yk
     ·
      obtain⟨wi,hpv,hpw'⟩:=(x1 p.1).mp p.2
      exact (dQ r.1 Ys p.1 yk wi hpv hpw' yj.symm).elim
   exact uJ (Rp wk yz)
  have Lm:M8 ⊆ C.erase v:=by
   intro u hu
   obtain⟨_,huU',_⟩:=Finset.mem_filter.mp hu
   obtain⟨huz,Wz,huw⟩:=(x1 u).mp huU'
   refine Finset.mem_erase.mpr ⟨Wz,?_⟩
   by_contra jV
   exact vK u hu (qW u ⟨jV,huz,huw⟩)
  have zN:p9 G z v w M8:=by
   refine⟨hzv,hwz,xz,⟨H9,cX⟩,
    fun u hu=>(x1 u).mp (Finset.mem_filter.mp hu).2.1,?_,?_,
    ⟨H4,fun hy02=>vK H4 hy02 (qW H4 V4),mS H4 V4⟩⟩
   ·
    have:Nonempty (M8:Set V):=⟨⟨H9,cX⟩⟩
    have hr : ∀ p:(M8:Set V),(G.induce (M8:Set V)).Reachable ⟨H9,cX⟩ p:=by
     intro p
     obtain⟨_,_,⟨wk⟩⟩:=Finset.mem_filter.mp p.2
     have Kb : ∀ {a b:U'},(G.induce U').Walk a b →
       ∀ (ha:a.1 ∈ M8) (hb:b.1 ∈ M8),(G.induce (M8:Set V)).Reachable ⟨a.1,ha⟩ ⟨b.1,hb⟩:=by
      intro a b wk'
      induction wk' with
      | @nil _ => intro _ _;exact .rfl
      | @cons a b _ Wu _ ihw =>
       intro ha2 hb2
       obtain⟨_,_,hra⟩:=Finset.mem_filter.mp ha2
       have x3:b.1 ∈ M8:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.2,
        hra.trans (SimpleGraph.Adj.reachable Wu)⟩
       exact (SimpleGraph.Adj.reachable
        (show (G.induce (M8:Set V)).Adj ⟨a.1,ha2⟩ ⟨b.1,x3⟩ from Wu)).trans
        (ihw x3 hb2)
     exact Kb wk cX p.2
    exact⟨fun a b=>(hr a).symm.trans (hr b)⟩
   ·
    intro u hu r hnr hrz hrv hrw hur
    obtain⟨_,huU',hru⟩:=Finset.mem_filter.mp hu
    have ug : r ∈ U' := (x1 r).mpr ⟨hrz,hrv,hrw⟩
    exact hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ug,
     hru.trans (SimpleGraph.Adj.reachable (show (G.induce U').Adj ⟨u,huU'⟩ ⟨r,ug⟩ from hur))⟩)
  have Qn:=Xw z v w M8 zN
  have Lr:M8.card < m:=by
   have h1:=Finset.card_le_card Lm
   have h2:=Finset.card_erase_lt_of_mem xy
   omega
  omega
 ·
  have xR:J9 ⊆ C.erase v:=by
   intro u yz
   obtain⟨huz,Wz,huw⟩:=xF u yz
   refine Finset.mem_erase.mpr ⟨Wz,?_⟩
   by_contra jV
   exact e5 u ⟨jV,huz,huw⟩ yz
  have Qo:p9 G z v w J9 :=
   ⟨hzv,hwz,xz,⟨Q4,Hv⟩,xF,Aj,dQ,
   ⟨H9,uJ,vB,uZ,vC⟩⟩
  have Qn:=Xw z v w J9 Qo
  have Lr:J9.card < m:=by
   have h1:=Finset.card_le_card xR
   have h2:=Finset.card_erase_lt_of_mem xy
   omega
  omega
end
end A6
namespace A1
namespace DartMap
noncomputable section
open scoped Classical
open PermCycles
lemma cP {D:Type} [Fintype D] (M:DartMap D)
  (qe qq:D) (Xb:M.qj) (Ws:qe≠qq) (K4:M.face qe=M.face qq) :
  (M.qg qe qq).qj ∧
  ∃ (ιV:M.Vert ≃ (M.qg qe qq).Vert),
   (∀ x:D,ιV (M.src x)=(M.qg qe qq).src (some (some x))) ∧
   (M.qg qe qq).src (some none) = ιV (M.src qe) ∧
   (M.qg qe qq).src none = ιV (M.src qq) ∧
   (M.qg qe qq).dst (some none) = ιV (M.src qq) ∧
   (M.qg qe qq).dst none = ιV (M.src qe) ∧
   (∀ x:D,(M.qg qe qq).φ (some (some x)) =
    if M.φ x=qe then some none else if M.φ x=qq then none else some (some (M.φ x))) ∧
   (∀ x y:D,M.face x≠M.face qe →
    ((M.qg qe qq).face (some (some x))=(M.qg qe qq).face (some (some y)) ↔
     M.face x=M.face y)):=by
 let M' := M.qg qe qq
 have a4 : ∀ a b:D,M'.σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b:=by
  intro a b
  change (qc (qc M.σ qe) (some qq)).SameCycle (some (some a)) (some (some b)) ↔ _
  rw[qn,qn]
 have J5:M'.src none=M'.src (some (some qq)) :=
  (qa _ _ _).mpr (q1 _ (some qq))
 have F6:M'.src (some none)=M'.src (some (some qe)):=by
  apply (qa _ _ _).mpr
  change (qc (qc M.σ qe) (some qq)).SameCycle (some none) (some (some qe))
  rw[qn]
  exact q1 M.σ qe
 let ιV:M.Vert ≃ M'.Vert :=
  Equiv.ofBijective
   (fun u=>Quotient.liftOn u (fun x=>M'.src (some (some x)))
    (fun a b Wu=>(qa _ _ _).mpr ((a4 a b).mpr Wu)))
   ⟨fun u v h=>by
    induction u using Quotient.ind with | _ a =>
    induction v using Quotient.ind with | _ b =>
    exact (qa M.σ a b).mpr ((a4 a b).mp ((qa _ _ _).mp h)),
   fun u=>by
    induction u using Quotient.ind with
    | _ o =>
     rcases o with _ | (_ | x)
     · exact⟨M.src qq,J5.symm⟩
     · exact⟨M.src qe,F6.symm⟩
     · exact⟨M.src x,rfl⟩⟩
 have T6 : ∀ x:D,ιV (M.src x)=M'.src (some (some x)):=fun _ => rfl
 have J2:M'.z4:=by
  have:Nonempty M'.Vert:=⟨ιV (M.src qe)⟩
  refine⟨⟨none⟩,⟨fun a b => ?_⟩⟩
  obtain⟨u,rfl⟩ := ιV.surjective a
  obtain⟨v,rfl⟩ := ιV.surjective b
  let xj:M.graph →g M'.graph :=
   ⟨ιV,fun {p q} ⟨zY,x,hps,hqt⟩ =>
    ⟨ιV.injective.ne zY,some (some x),
     (T6 x).symm.trans (congrArg ιV hps),
     (T6 (M.α x)).symm.trans (congrArg ιV hqt)⟩⟩
  exact SimpleGraph.Reachable.map xj (Xb.1.2 u v)
 have Xm : M'.qj:=by
  refine⟨J2,?_⟩
  have hV:=M.X5 qe qq
  have hF:=M.pQ qe qq Ws K4
  have hE:=M.sU qe qq
  have:=Xb.2
  dsimp only[M']
  omega
 have Y0 : ∀ x:D,M'.φ (some (some x)) =
   if M.φ x=qe then some none else if M.φ x=qq then none else some (some (M.φ x)):=by
  intro x
  rw[show M'.φ = qc (qc M.φ qe) (some qq) * Equiv.swap none (some none) from
   M.u8 qe qq Ws]
  have wq:Equiv.swap (none:Option (Option D)) (some none) (some (some x))=some (some x) :=
   m7 (by simp) (by simp)
  rw[m9,wq]
  dsimp only[qc]
  by_cases h1:M.φ x=qe
  · simp[h1]
  · by_cases h2:M.φ x=qq <;> simp[h1,h2,Ws.symm]
 have e0 : ∀ x:D,M.face x≠M.face qe →
   ∀ n : ℕ,(M'.φ ^ n) (some (some x))=some (some ((M.φ ^ n) x)):=by
  intro x hx n
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw[pow_succ',m9,ih,Y0]
   have Wt:M.φ ((M.φ ^ n) x)≠qe:=fun h=>hx
    ((q6 M.φ n x).symm.trans ((congrArg M.face h).symm.trans (M.face_φ _)).symm)
   have Ww:M.φ ((M.φ ^ n) x)≠qq:=fun h=>hx
    ((q6 M.φ n x).symm.trans (((congrArg M.face h).trans K4.symm).symm.trans (M.face_φ _)).symm)
   simp[Wt,Ww,pow_succ',m9]
 have Kl : ∀ x y:D,M.face x≠M.face qe →
   (M'.face (some (some x))=M'.face (some (some y)) ↔ M.face x=M.face y):=by
  intro x y hx
  simp only[face,qa,qb]
  constructor
  · rintro⟨n,hn⟩;rw[e0 x hx n] at hn;exact⟨n,Option.some.inj (Option.some.inj hn)⟩
  · rintro⟨n,hn⟩;exact⟨n,by rw[e0 x hx n,hn]⟩
 exact⟨Xm,ιV,T6,F6,J5,J5,F6,Y0,Kl⟩
end
end DartMap
end A1
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
lemma z2 {D:Type} [Fintype D] (M:DartMap D) (zl:M.zf)
  (qk:D) {r s : ℕ} (hr:r < M.qs (M.src qk)) (hs:s < M.qs (M.src qk))
  (Wq:M.dst ((M.σ ^ r) qk)=M.dst ((M.σ ^ s) qk)):r=s:=by
 have hd:(M.σ ^ r) qk=(M.σ ^ s) qk :=
  zl.2 _ _ ((M.q4 r qk).trans (M.q4 s qk).symm) Wq
 exact (M.ql qk hr hs).mp hd
lemma aZ {D:Type} [Fintype D] (M:DartMap D) (zl:M.zf)
  (qk:D) (u:M.Vert) :
  M.graph.Adj (M.src qk) u ↔ ∃ r < M.qs (M.src qk),u=M.dst ((M.σ ^ r) qk):=by
 constructor
 ·
  rintro⟨_,d,hds,hdt⟩
  have D1:M.σ.SameCycle qk d:=((qa M.σ d qk).mp hds).symm
  obtain⟨m,_,hm⟩:=q2 M.σ D1
  let k:=M.qs (M.src qk)
  have Xl:=(M.qt qk).1
  have Xc : ∀ q : ℕ,(M.σ ^ (k * q)) qk=qk:=by
   intro q;induction q with
   | zero=>simp
   | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Xl,ih]
  have Wy:(M.σ ^ (m % k)) qk=d:=by
   rw[← hm]
   conv_rhs=>rw[← Nat.div_add_mod m k,add_comm,pow_add,m9,Xc]
  exact⟨m % k,Nat.mod_lt m (M.z8 (M.src qk)),by rw[← hdt,Wy]⟩
 ·
  rintro⟨r,_,rfl⟩
  exact⟨by rw[← M.q4 r qk];exact zl.1 ((M.σ ^ r) qk),
   (M.σ ^ r) qk,M.q4 r qk,rfl⟩
lemma hW {V:Type} [Fintype V] (G:SimpleGraph V) (k : ℕ)
  (B2:IsKVertexConnected G k) (v:V) :
  k ≤ (Finset.univ.filter (G.Adj v)).card:=by
 by_contra Xh
 let N:Finset V:=Finset.univ.filter (G.Adj v)
 have Ps:N.card < k:=by dsimp[N];omega
 have l7 : ∃ u:V,u≠v ∧ u ∉ N:=by
  by_contra Wx;push Not at Wx
  have Wr:(Finset.univ:Finset V) ⊆ insert v N:=by
   intro u _
   by_cases Wz:u=v
   · simp[Wz]
   · simp[Wx u Wz]
  have Yi:Fintype.card V ≤ (insert v N).card:=Finset.card_le_card Wr
  have nr:(insert v N).card ≤ N.card+1:=Finset.card_insert_le v N
  have:=B2.1
  omega
 obtain⟨u,Wz,huN⟩:=l7
 have hc:=B2.2 N Ps
 have Pa:v ∈ ((N:Set V)ᶜ):=by simp[N]
 have hJ:u ∈ ((N:Set V)ᶜ):=by simpa using huN
 obtain⟨wk⟩:=hc.preconnected ⟨v,Pa⟩ ⟨u,hJ⟩
 cases wk with
 | nil=>exact Wz rfl
 | @cons _ w _ hvw _ =>
  exact w.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvw⟩))
lemma mK {D:Type} [Fintype D] (M:DartMap D)
  (zl:M.zf) (h3conn:IsKVertexConnected M.graph 3) (z:M.Vert) :
  3 ≤ M.qs z:=by
 induction z using Quotient.ind with
 | _ qk =>
  change 3 ≤ M.qs (M.src qk)
  have h3:=hW M.graph 3 h3conn (M.src qk)
  have Wr:Finset.univ.filter (M.graph.Adj (M.src qk)) ⊆
    (Finset.range (M.qs (M.src qk))).image (fun r=>M.dst ((M.σ ^ r) qk)):=by
   intro u hu
   obtain⟨r,hr,rfl⟩:=(aZ M zl qk u).mp (Finset.mem_filter.mp hu).2
   exact Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,rfl⟩
  have Yi:=(Finset.card_le_card Wr).trans Finset.card_image_le
  rw[Finset.card_range] at Yi
  omega
lemma eX {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (h3conn:IsKVertexConnected M.graph 3)
  (qk:D) {a b : ℕ} (Wu:a < b) (hb:b < M.qs (M.src qk)) :
  M.face ((M.σ ^ a) qk)≠M.face ((M.σ ^ b) qk):=by
 intro dF
 let z:=M.src qk
 let k:=M.qs (M.src qk)
 change b < k at hb
 let d : ℕ → D:=fun r=>(M.σ ^ r) qk
 let w : ℕ → M.Vert:=fun r=>M.dst (d r)
 have L4:d a≠d b:=fun h=>by
  have:=(M.ql qk (by omega) hb).mp h;omega
 obtain⟨D7,ιV,T6,Ei,Ug,Tq,Vi,bN,_⟩ :=
  M.cP (d a) (d b) Xb L4 dF
 let qh:=M.qg (d a) (d b)
 have aX:M.src (d a)=z:=M.q4 a qk
 have cK:M.src (d b)=z:=M.q4 b qk
 let ch:=H5 qh (some none)
 have d7 : ∀ v:qh.Vert,
   ∑ o ∈ Finset.univ.filter (fun o=>qh.src o=v),ch.1 o=0:=by
  intro v
  change bdry qh ch v=0
  rw[d6,Ei,Tq,aX,cK,sub_self]
 obtain⟨χ,hχ⟩:=eM qh D7 ch.1 ch.2 d7
 have T3 : ∀ o:Option (Option D),χ (qh.face o) - χ (qh.face (qh.σ o))=ch.1 o:=fun o=>by
  rw[← qh.k1];exact hχ o
 have cF : ∀ x:D,ch.1 (some (some x))=0:=fun x=>by
  have hα : qh.α (some none)=none:=rfl
  simp[ch,H5,hα]
 have Cd:ch.1 none = -1:=by
  have hα : qh.α (some none)=none:=rfl
  simp[ch,H5,hα]
 have Aa : ∀ r : ℕ,a ≤ r → r+1 < b →
   χ (qh.face (some (some (d (r+1))))) = χ (qh.face (some (some (d r)))):=by
  intro r har hrb
  have h1:M.σ (d r)=d (r+1):=by simp[d,pow_succ',m9]
  have p3:d (r+1)≠d a:=fun h=>by
   have:=(M.ql qk (by omega) (by omega)).mp h;omega
  have jL:d (r+1)≠d b:=fun h=>by
   have:=(M.ql qk (by omega) hb).mp h;omega
  have hσ1:qh.σ (some (some (d r)))=some (some (d (r+1))):=by
   change (qc (qc M.σ (d a)) (some (d b))) (some (some (d r))) = _
   simp[qc,h1,p3,jL]
  have eq:=T3 (some (some (d r)))
  rw[hσ1,cF] at eq;linarith
 have Dy : ∀ j : ℕ,j ≤ b - 1 - a →
   χ (qh.face (some (some (d (a+j))))) = χ (qh.face (some (some (d a)))):=by
  intro j;induction j with
  | zero=>intro _;simp
  | succ j ih =>
   intro hj
   rw[show a+(j+1)=(a+j)+1 by omega,Aa (a+j) (by omega) (by omega)]
   exact ih (by omega)
 have Vu : χ (qh.face (some (some (d (b - 1))))) = χ (qh.face (some (some (d a)))):=by
  have:=Dy (b - 1 - a) le_rfl
  rwa[show a+(b - 1 - a)=b - 1 by omega] at this
 have nB : χ (qh.face (some (some (d b)))) = χ (qh.face (some (some (d a))))+1:=by
  have h1:M.σ (d (b - 1))=d b:=by
   change M.σ ((M.σ ^ (b - 1)) qk)=(M.σ ^ b) qk
   rw[← m9,← pow_succ',show b - 1+1=b by omega]
  have p3:d b≠d a:=L4.symm
  have Nm:qh.σ (some (some (d (b - 1))))=none:=by
   change (qc (qc M.σ (d a)) (some (d b))) (some (some (d (b - 1))))=none
   simp[qc,h1,p3]
  have hR:qh.σ none=some (some (d b)):=rfl
  have ks:=T3 (some (some (d (b - 1))))
  rw[Nm,cF] at ks
  have kj:=T3 none
  rw[hR,Cd] at kj
  linarith
 have zw : ∀ r,w r≠z:=fun r h=>zl.1 (d r) ((M.q4 r qk).trans h.symm)
 have Az:qh.face (some (some (M.φ (d a))))=qh.face (some (some (d a))):=by
  have Wt:M.φ (d a)≠d a:=fun h=>zw a ((M.src_φ (d a)).symm.trans (by rw[h,aX]))
  have Ww:M.φ (d a)≠d b:=fun h=>zw a ((M.src_φ (d a)).symm.trans (by rw[h,cK]))
  have zs:qh.φ (some (some (d a)))=some (some (M.φ (d a))):=by
   rw[bN];simp[Wt,Ww]
  rw[← zs];exact qh.face_φ _
 have Tj:qh.face (some (some (M.φ (d b))))=qh.face (some (some (d b))):=by
  have Wt:M.φ (d b)≠d a:=fun h=>zw b ((M.src_φ (d b)).symm.trans (by rw[h,aX]))
  have Ww:M.φ (d b)≠d b:=fun h=>zw b ((M.src_φ (d b)).symm.trans (by rw[h,cK]))
  have zs:qh.φ (some (some (d b)))=some (some (M.φ (d b))):=by
   rw[bN];simp[Wt,Ww]
  rw[← zs];exact qh.face_φ _
 have X8 : ∀ u:M.Vert,u≠z →
   ∀ x y:D,M.src x=u → M.src y=u →
    χ (qh.face (some (some x))) = χ (qh.face (some (some y))):=by
  intro u huz
  have s6 : ∀ x:D,M.src x=u →
    χ (qh.face (some (some (M.σ x)))) = χ (qh.face (some (some x))):=by
   intro x hx
   have p3:M.σ x≠d a:=fun h=>huz (by rw[← hx,← M.src_σ x,h,aX])
   have jL:M.σ x≠d b:=fun h=>huz (by rw[← hx,← M.src_σ x,h,cK])
   have hσ1:qh.σ (some (some x))=some (some (M.σ x)):=by
    change (qc (qc M.σ (d a)) (some (d b))) (some (some x)) = _
    simp[qc,p3,jL]
   have eq:=T3 (some (some x))
   rw[hσ1,cF] at eq;linarith
  have v7 : ∀ (n : ℕ) (x:D),M.src x=u →
    χ (qh.face (some (some ((M.σ ^ n) x)))) = χ (qh.face (some (some x))):=by
   intro n;induction n with
   | zero=>intro _ _;rfl
   | succ n ih =>
    intro x hx
    rw[pow_succ',m9,s6 _ ((M.q4 n x).trans hx),ih x hx]
  intro x y hx hy
  obtain⟨n,hn⟩:=(qb M.σ x y).mp ((qa M.σ x y).mp (hx.trans hy.symm))
  rw[← hn,v7 n x hx]
 let Sz:Set M.Vert:=(↑({z}:Finset M.Vert):Set M.Vert)ᶜ
 have Hx:=h3conn.2 {z} (by simp)
 have Ng:w a ∈ Sz:=by simp[Sz,zw a]
 have Ay:w b ∈ Sz:=by simp[Sz,zw b]
 obtain⟨wk⟩:=Hx.preconnected ⟨w a,Ng⟩ ⟨w b,Ay⟩
 have kR : ∀ {p q:Sz},(M.graph.induce Sz).Walk p q →
   ∀ x y:D,M.src x=p.1 → M.src y=q.1 →
    χ (qh.face (some (some x))) = χ (qh.face (some (some y))):=by
  intro p q wk'
  induction wk' with
  | @nil u =>
   intro x y hx hy
   exact X8 u.1 (by simpa[Sz] using u.2) x y hx hy
  | @cons p q' r hpq _ ihw =>
   intro x y hx hy
   obtain⟨_,e,hes,het⟩:=(show M.graph.Adj p.1 q'.1 from hpq)
   have r1:=X8 p.1 (by simpa[Sz] using p.2) x e hx hes
   have r2 : χ (qh.face (some (some e))) = χ (qh.face (some (some (M.α e)))):=by
    have eq:=hχ (some (some e))
    rw[cF] at eq
    change χ (qh.face (some (some e))) - χ (qh.face (some (some (M.α e))))=0 at eq
    linarith
   exact (r1.trans r2).trans (ihw (M.α e) y het hy)
 have Wq:=kR wk (M.φ (d a)) (M.φ (d b)) (M.src_φ (d a)) (M.src_φ (d b))
 rw[Az,Tj] at Wq
 linarith
lemma gW {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (h3conn:IsKVertexConnected M.graph 3)
  (qk:D) {a b : ℕ} (Wu:a < b) (hb:b < M.qs (M.src qk))
  {v:M.Vert} (hvz:v≠M.src qk)
  (Qi:M.G2 v (M.face ((M.σ ^ a) qk)))
  (Ft:M.G2 v (M.face ((M.σ ^ b) qk))) :
  (b=a+1 ∧ v=M.dst ((M.σ ^ a) qk)) ∨
  (a=0 ∧ b=M.qs (M.src qk) - 1 ∧ v=M.dst ((M.σ ^ (M.qs (M.src qk) - 1)) qk)):=by
 let z:=M.src qk
 let k:=M.qs (M.src qk)
 change b < k at hb
 have ya:3 ≤ k:=mK M zl h3conn (M.src qk)
 let d : ℕ → D:=fun r=>(M.σ ^ r) qk
 let w : ℕ → M.Vert:=fun r=>M.dst (d r)
 have K1 : ∀ r,M.src (d r)=z:=fun r=>M.q4 r qk
 have zw : ∀ r,w r≠z:=fun r h=>zl.1 (d r) ((K1 r).trans h.symm)
 obtain⟨xa,j0,Gy⟩:=Qi
 obtain⟨xb,y8,Sp⟩:=Ft
 have Mi:M.face (d a)≠M.face (d b):=eX M Xb zl h3conn qk Wu hb
 have Tf:d a≠xa:=fun h=>hvz (j0.symm.trans (h ▸ K1 a))
 have wV:d b≠xb:=fun h=>hvz (y8.symm.trans (h ▸ K1 b))
 obtain⟨D7,C9,M9,yK,Em,Vv,Um,bN,hother1⟩ :=
  M.cP (d a) xa Xb Tf Gy.symm
 let qh:=M.qg (d a) xa
 have Da:qh.face (some (some (d b)))=qh.face (some (some xb)) :=
  (hother1 (d b) xb Mi.symm).mpr Sp.symm
 have Ta:(some (some (d b)):Option (Option D))≠some (some xb) :=
  fun h=>wV (Option.some.inj (Option.some.inj h))
 obtain⟨E6,D3,cG,Vm,xY,Ve,Ra,He,_⟩ :=
  qh.cP (some (some (d b))) (some (some xb)) D7 Ta Da
 let qi:=qh.qg (some (some (d b))) (some (some xb))
 let o2:D → Option (Option (Option (Option D))):=fun x=>some (some (some (some x)))
 let C7:Option (Option (Option (Option D))):=some (some (some none))
 let D8:Option (Option (Option (Option D))):=none
 have Jv:qi.src C7=D3 (C9 z):=by
  rw[← cG (some none),yK,K1 a]
 have Ru:qi.dst C7=D3 (C9 v):=by
  change qi.src (some (some none))=D3 (C9 v)
  rw[← cG none,Em,j0]
 have Ln:qi.src D8=D3 (C9 v):=by
  rw[xY,← M9 xb,y8]
 have Rs:qi.dst D8=D3 (C9 z):=by
  rw[Ra,← M9 (d b),K1 b]
 let ch:=H5 qi C7+H5 qi D8
 have d7 : ∀ u:qi.Vert,
   ∑ o ∈ Finset.univ.filter (fun o=>qi.src o=u),ch.1 o=0:=by
  intro u
  change bdry qi ch u=0
  rw[map_add,Pi.add_apply,d6,d6,Jv,Ru,Ln,Rs]
  ring
 obtain⟨χ,hχ⟩:=eM qi E6 ch.1 ch.2 d7
 have T3 : ∀ o,χ (qi.face o) - χ (qi.face (qi.σ o))=ch.1 o:=fun o=>by
  rw[← qi.k1];exact hχ o
 have mU : ∀ x:D,ch.1 (o2 x)=0:=fun x=>by
  have hα1:qi.α C7=some (some none):=rfl
  have hα2:qi.α D8=some none:=rfl
  simp[ch,H5,o2,C7,D8,hα1,hα2]
 have Fa:ch.1 (some none) = -1:=by
  have hα1:qi.α C7=some (some none):=rfl
  have hα2:qi.α D8=some none:=rfl
  simp[ch,H5,C7,D8,hα1,hα2]
 have t4 : ∀ x:D,M.σ x≠d a → M.σ x≠xa → M.σ x≠d b → M.σ x≠xb →
   χ (qi.face (o2 (M.σ x))) = χ (qi.face (o2 x)):=by
  intro x h1 h2 h3 h4
  have Jq:qh.σ (some (some x))=some (some (M.σ x)):=by
   change (qc (qc M.σ (d a)) (some xa)) (some (some x)) = _
   simp[qc,h1,h2]
  have Lt:qi.σ (o2 x)=o2 (M.σ x):=by
   change (qc (qc qh.σ (some (some (d b)))) (some (some (some xb))))
    (some (some (some (some x)))) = _
   simp[qc,Jq,h3,h4,o2]
  have eq:=T3 (o2 x)
  rw[Lt,mU] at eq;linarith
 have Z0 : ∀ r,M.σ (d r)≠xa ∧ M.σ (d r)≠xb:=fun r=>by
  have Xp:M.src (M.σ (d r))=z:=(M.src_σ (d r)).trans (K1 r)
  exact⟨fun h=>hvz (j0.symm.trans (h ▸ Xp)),
     fun h=>hvz (y8.symm.trans (h ▸ Xp))⟩
 have rP : ∀ j : ℕ,j < b - a →
   χ (qi.face (o2 (d (a+j)))) = χ (qi.face (o2 (d a))):=by
  intro j;induction j with
  | zero=>intro _;simp
  | succ j ih =>
   intro hj
   have h1:M.σ (d (a+j))=d (a+j+1):=by simp[d,pow_succ',m9]
   have xn:M.σ (d (a+j))≠d a:=by
    rw[h1];intro h;have:=(M.ql qk (by omega) (by omega)).mp h;omega
   have vf:M.σ (d (a+j))≠d b:=by
    rw[h1];intro h;have:=(M.ql qk (by omega) hb).mp h;omega
   rw[show a+(j+1)=a+j+1 by omega,← h1,
    t4 (d (a+j)) xn (Z0 _).1 vf (Z0 _).2]
   exact ih (by omega)
 have nB : χ (qi.face (o2 (d b))) = χ (qi.face (o2 (d a)))+1:=by
  have jj:=rP (b - 1 - a) (by omega)
  rw[show a+(b - 1 - a)=b - 1 by omega] at jj
  have h1:M.σ (d (b - 1))=d b:=by
   change M.σ ((M.σ ^ (b - 1)) qk)=(M.σ ^ b) qk
   rw[← m9,← pow_succ',show b - 1+1=b by omega]
  have xn:d b≠d a:=fun h=>by
   have:=(M.ql qk hb (by omega)).mp h;omega
  have jg:d b≠xa:=fun h=>hvz (j0.symm.trans (h ▸ K1 b))
  have Nt:qh.σ (some (some (d (b - 1))))=some (some (d b)):=by
   change (qc (qc M.σ (d a)) (some xa)) (some (some (d (b - 1)))) = _
   simp[qc,h1,xn,jg]
  have Qc:qi.σ (o2 (d (b - 1)))=some none:=by
   change (qc (qc qh.σ (some (some (d b)))) (some (some (some xb))))
    (some (some (some (some (d (b - 1))))))=some none
   simp[qc,Nt]
  have Px:qi.σ (some none)=o2 (d b):=by
   change (qc (qc qh.σ (some (some (d b)))) (some (some (some xb))))
    (some none)=o2 (d b)
   simp[qc,o2,wV]
  have ks:=T3 (o2 (d (b - 1)))
  rw[Qc,mU] at ks
  have kj:=T3 (some none)
  rw[Px,Fa] at kj
  linarith
 have nH : ∀ j : ℕ,j < k - b →
   χ (qi.face (o2 (d (b+j)))) = χ (qi.face (o2 (d a)))+1:=by
  intro j;induction j with
  | zero=>intro _;simpa using nB
  | succ j ih =>
   intro hj
   have h1:M.σ (d (b+j))=d (b+j+1):=by simp[d,pow_succ',m9]
   have xn:M.σ (d (b+j))≠d a:=by
    rw[h1];intro h;have:=(M.ql qk (by omega) (by omega)).mp h;omega
   have vf:M.σ (d (b+j))≠d b:=by
    rw[h1];intro h;have:=(M.ql qk (by omega) hb).mp h;omega
   rw[show b+(j+1)=b+j+1 by omega,← h1,
    t4 (d (b+j)) xn (Z0 _).1 vf (Z0 _).2]
   exact ih (by omega)
 have Bc : ∀ s : ℕ,s < a →
   χ (qi.face (o2 (d s))) = χ (qi.face (o2 (d a)))+1:=by
  intro s hsa
  have wn:=nH (k - 1 - b) (by omega)
  rw[show b+(k - 1 - b)=k - 1 by omega] at wn
  have cB:M.σ (d (k - 1))=d 0:=by
   change M.σ ((M.σ ^ (k - 1)) qk)=qk
   rw[← m9,← pow_succ',show k - 1+1=k by omega]
   exact (M.qt qk).1
  have Bb : χ (qi.face (o2 (d 0))) = χ (qi.face (o2 (d a)))+1:=by
   have xn:M.σ (d (k - 1))≠d a:=by
    rw[cB];intro h;have:=(M.ql qk (by omega) (by omega)).mp h;omega
   have vf:M.σ (d (k - 1))≠d b:=by
    rw[cB];intro h;have:=(M.ql qk (by omega) hb).mp h;omega
   rw[← cB,t4 (d (k - 1)) xn (Z0 _).1 vf (Z0 _).2]
   exact wn
  clear wn cB
  induction s with
  | zero=>exact Bb
  | succ s ih =>
   have h1:M.σ (d s)=d (s+1):=by simp[d,pow_succ',m9]
   have xn:M.σ (d s)≠d a:=by
    rw[h1];intro h;have:=(M.ql qk (by omega) (by omega)).mp h;omega
   have vf:M.σ (d s)≠d b:=by
    rw[h1];intro h;have:=(M.ql qk (by omega) hb).mp h;omega
   rw[← h1,t4 (d s) xn (Z0 _).1 vf (Z0 _).2]
   exact ih (by omega)
 have uB : ∀ r < k,w r≠v → qi.face (o2 (M.φ (d r)))=qi.face (o2 (d r)):=by
  intro r _ hwr
  have Wt:M.φ (d r)≠d a:=fun h=>zw r ((M.src_φ (d r)).symm.trans (by rw[h,K1 a]))
  have Ww:M.φ (d r)≠xa:=fun h=>hwr ((M.src_φ (d r)).symm.trans (by rw[h,j0]))
  have vj:M.φ (d r)≠d b:=fun h=>zw r ((M.src_φ (d r)).symm.trans (by rw[h,K1 b]))
  have wz:M.φ (d r)≠xb:=fun h=>hwr ((M.src_φ (d r)).symm.trans (by rw[h,y8]))
  have hφ1:qh.φ (some (some (d r)))=some (some (M.φ (d r))):=by
   rw[bN];simp[Wt,Ww]
  have hφ2:qi.φ (o2 (d r))=o2 (M.φ (d r)):=by
   rw[He];simp[hφ1,vj,wz,o2]
  rw[← hφ2];exact qi.face_φ _
 have X8 : ∀ u:M.Vert,u≠z → u≠v →
   ∀ x y:D,M.src x=u → M.src y=u →
    χ (qi.face (o2 x)) = χ (qi.face (o2 y)):=by
  intro u huz Wz
  have s6 : ∀ x:D,M.src x=u → χ (qi.face (o2 (M.σ x))) = χ (qi.face (o2 x)):=by
   intro x hx
   have f7:M.src (M.σ x)=u:=(M.src_σ x).trans hx
   exact t4 x
    (fun h=>huz (f7.symm.trans (h ▸ K1 a)))
    (fun h=>Wz (f7.symm.trans (h ▸ j0)))
    (fun h=>huz (f7.symm.trans (h ▸ K1 b)))
    (fun h=>Wz (f7.symm.trans (h ▸ y8)))
  have v7 : ∀ (n : ℕ) (x:D),M.src x=u →
    χ (qi.face (o2 ((M.σ ^ n) x))) = χ (qi.face (o2 x)):=by
   intro n;induction n with
   | zero=>intro _ _;rfl
   | succ n ih =>
    intro x hx
    rw[pow_succ',m9,s6 _ ((M.q4 n x).trans hx),ih x hx]
  intro x y hx hy
  obtain⟨n,hn⟩:=(qb M.σ x y).mp ((qa M.σ x y).mp (hx.trans hy.symm))
  rw[← hn,v7 n x hx]
 let xt:Set M.Vert:=(↑({z,v}:Finset M.Vert):Set M.Vert)ᶜ
 have Td:=h3conn.2 {z,v} (by have:=Finset.card_le_two (a:=z) (b:=v);omega)
 have Er : ∀ r s : ℕ,a ≤ r → r < b → s < k → ¬ (a ≤ s ∧ s < b) →
   w r≠v → w s≠v → False:=by
  intro r s har hrb hsk hns hwr hws
  have Qa:w r ∈ xt:=by simp[xt,zw r,hwr]
  have Jr:w s ∈ xt:=by simp[xt,zw s,hws]
  obtain⟨wk⟩:=Td.preconnected ⟨w r,Qa⟩ ⟨w s,Jr⟩
  have kR : ∀ {p q:xt},(M.graph.induce xt).Walk p q →
    ∀ x y:D,M.src x=p.1 → M.src y=q.1 →
     χ (qi.face (o2 x)) = χ (qi.face (o2 y)):=by
   intro p q wk'
   induction wk' with
   | @nil u =>
    intro x y hx hy
    have hu:u.1≠z ∧ u.1≠v:=by simpa[xt,not_or] using u.2
    exact X8 u.1 hu.1 hu.2 x y hx hy
   | @cons p q' _ hpq _ ihw =>
    intro x y hx hy
    obtain⟨_,e,hes,het⟩:=(show M.graph.Adj p.1 q'.1 from hpq)
    have hp:p.1≠z ∧ p.1≠v:=by simpa[xt,not_or] using p.2
    have r1:=X8 p.1 hp.1 hp.2 x e hx hes
    have r2 : χ (qi.face (o2 e)) = χ (qi.face (o2 (M.α e))):=by
     have eq:=hχ (o2 e)
     rw[mU] at eq
     change χ (qi.face (o2 e)) - χ (qi.face (o2 (M.α e)))=0 at eq
     linarith
    exact (r1.trans r2).trans (ihw (M.α e) y het hy)
  have Wq:=kR wk (M.φ (d r)) (M.φ (d s)) (M.src_φ (d r)) (M.src_φ (d s))
  rw[uB r (by omega) hwr,uB s hsk hws] at Wq
  have Wa : χ (qi.face (o2 (d r))) = χ (qi.face (o2 (d a))):=by
   have:=rP (r - a) (by omega)
   rwa[show a+(r - a)=r by omega] at this
  have Ux : χ (qi.face (o2 (d s))) = χ (qi.face (o2 (d a)))+1:=by
   by_cases dN:s < a
   · exact Bc s dN
   ·
    have ru:b ≤ s:=by omega
    have:=nH (s - b) (by omega)
    rwa[show b+(s - b)=s by omega] at this
  linarith
 by_cases k5 : ∃ r : ℕ,a ≤ r ∧ r < b ∧ w r≠v
 ·
  obtain⟨r,har,hrb,hwr⟩:=k5
  have e5 : ∀ s : ℕ,s < k → ¬ (a ≤ s ∧ s < b) → w s=v :=
   fun s hsk hns=>by_contra fun hws=>Er r s har hrb hsk hns hwr hws
  have kd:a=0:=by
   by_contra Wd
   have jo:=e5 0 (by omega) (by omega)
   have ki:=e5 b hb (by omega)
   have:=z2 M zl qk (by omega:0 < k) hb (jo.trans ki.symm)
   omega
  have nl:b=k - 1:=by
   by_contra Rq
   have ki:=e5 b hb (by omega)
   have Db:=e5 (k - 1) (by omega) (by omega)
   have:=z2 M zl qk hb (by omega:k - 1 < k) (ki.trans Db.symm)
   omega
  exact Or.inr ⟨kd,nl,(e5 (k - 1) (by omega) (by omega)).symm⟩
 ·
  push Not at k5
  have nh:w a=v:=k5 a le_rfl Wu
  have jf:b=a+1:=by
   by_contra Ws
   have Qy:a+1 < b:=by omega
   have nc:w (a+1)=v:=k5 (a+1) (by omega) Qy
   have:=z2 M zl qk (by omega:a < k) (by omega:a+1 < k) (nh.trans nc.symm)
   omega
  exact Or.inl ⟨jf,nh.symm⟩
lemma Cx {W:Type} {G:SimpleGraph W} {a b:W} (Wu:a≠b)
  (p:G.Walk a b) (hp:p.IsPath) :
  let I:Set W:={ x:W | x ∈ p.support ∧ x≠b }
  a ∈ I ∧ (G.induce I).Connected ∧ ∃ u ∈ I,G.Adj u b:=by
 induction p with
 | nil=>exact (Wu rfl).elim
 | @cons u c b huc q ih =>
  have pX:=hp.support_nodup
  rw[Walk.support_cons,List.nodup_cons] at pX
  obtain⟨Vb,sX⟩:=pX
  have xS:q.IsPath:=Walk.IsPath.of_cons hp
  by_cases hcb:c=b
  ·
   subst hcb
   have Am:q=Walk.nil:=by
    cases q with
    | nil=>rfl
    | @cons _ w _ _ r =>
     exfalso
     rw[Walk.support_cons,List.nodup_cons] at sX
     exact sX.1 (Walk.end_mem_support r)
   subst Am
   let I:Set W:={ x:W | x ∈ (Walk.cons huc Walk.nil).support ∧ x≠c }
   have uj:u ∈ I:=⟨by simp,Wu⟩
   have sS : ∀ x ∈ I,x=u:=by
    rintro x ⟨sH,hxc⟩
    simp only[Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at sH
    exact sH.resolve_right hxc
   have:Nonempty I:=⟨⟨u,uj⟩⟩
   refine⟨uj,⟨fun x y => ?_⟩,u,uj,huc⟩
   have hx:x=⟨u,uj⟩:=Subtype.ext (sS x.1 x.2)
   have hy:y=⟨u,uj⟩:=Subtype.ext (sS y.1 y.2)
   rw[hx,hy]
  ·
   obtain⟨hcIq,Dc,B0,Ql,zR⟩:=ih hcb xS
   let Iq:Set W:={ x:W | x ∈ q.support ∧ x≠b }
   let Ip:Set W:={ x:W | x ∈ (Walk.cons huc q).support ∧ x≠b }
   have yh:u ∈ Ip:=⟨by simp,Wu⟩
   have bA:Iq ⊆ Ip:=fun x ⟨hx,Xv⟩=>⟨by simp[hx],Xv⟩
   have:Nonempty Ip:=⟨⟨u,yh⟩⟩
   let xj:G.induce Iq →g G.induce Ip:=⟨fun z=>⟨z.1,bA z.2⟩,fun h=>h⟩
   have hr : ∀ z:Ip,(G.induce Ip).Reachable ⟨u,yh⟩ z:=by
    intro z
    rcases (by simpa[Ip] using z.2.1:z.1=u ∨ z.1 ∈ q.support) with Zn | hzq
    · have:z=⟨u,yh⟩:=Subtype.ext Zn;rw[this]
    ·
     have r1:(G.induce Ip).Reachable ⟨u,yh⟩ ⟨c,bA hcIq⟩ :=
      SimpleGraph.Adj.reachable (show (G.induce Ip).Adj ⟨u,yh⟩ ⟨c,bA hcIq⟩ from huc)
     exact r1.trans (Reachable.map xj (Dc.preconnected ⟨c,hcIq⟩ ⟨z.1,hzq,z.2.2⟩))
   exact⟨yh,⟨fun x y=>(hr x).symm.trans (hr y)⟩,B0,bA Ql,zR⟩
theorem Ma {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (Zp:4 ≤ M.V)
  (h3conn:IsKVertexConnected M.graph 3) (qk:D) :
  let k:=M.qs (M.src qk)
  ∃ I:Fin k → Set M.Vert,
   (∀ r:Fin k,M.src qk ∉ I r) ∧
   (∀ r:Fin k,M.dst ((M.σ ^ r.1) qk) ∈ I r) ∧
   (∀ r s:Fin k,r≠s → Disjoint (I r) (I s)) ∧
   (∀ r:Fin k,(M.graph.induce (I r)).Connected) ∧
   (∀ r:Fin k,∃ u ∈ I r,∃ v ∈ I ⟨(r.1+1) % k,Nat.mod_lt _ (M.z8 _)⟩,
    M.graph.Adj u v):=by
 let z:=M.src qk
 let k:=M.qs (M.src qk)
 have ya:3 ≤ k:=mK M zl h3conn (M.src qk)
 let d : ℕ → D:=fun r=>(M.σ ^ r) qk
 let w : ℕ → M.Vert:=fun r=>M.dst (d r)
 let h : ℕ → M.Face:=fun r=>M.face (d r)
 have zw : ∀ r,w r≠z:=fun r Wq=>zl.1 (d r) ((M.q4 r qk).trans Wq.symm)
 let S : ℕ → Set M.Vert:=fun m=>{ v:M.Vert | v≠z ∧ M.G2 v (h m) }
 have bQ : ∀ r:Fin k,
   let rn:=(r.1+1) % k
   ∃ (Zh:w r.1 ∈ S rn) (Zq:w rn ∈ S rn),
    (M.graph.induce (S rn)).Reachable ⟨w r.1,Zh⟩ ⟨w rn,Zq⟩:=by
  intro r
  let rn:=(r.1+1) % k
  have w6:rn < k:=Nat.mod_lt _ (by omega)
  have Tn:d rn=M.σ (d r.1):=by
   by_cases Xh:r.1+1 < k
   ·
    have hm:rn=r.1+1:=Nat.mod_eq_of_lt Xh
    rw[hm];simp[d,pow_succ',m9]
   ·
    have P0:r.1=k - 1:=by omega
    have hm:rn=0:=by
     dsimp[rn];rw[show r.1+1=k by omega,Nat.mod_self]
    rw[hm,P0]
    change qk=M.σ ((M.σ ^ (k - 1)) qk)
    rw[← m9,← pow_succ',show k - 1+1=k by omega]
    exact (M.qt qk).1.symm
  let L:=M.qr (M.face (d rn))
  have ng:3 ≤ L:=M.v9 Xb.1 zl (by omega) (M.face (d rn))
  have V1 : ∀ j : ℕ,j < L - 1 → M.src ((M.φ ^ (j+1)) (d rn)) ∈ S rn:=by
   intro j hj
   let ej:=(M.φ ^ (j+1)) (d rn)
   have nf:M.face ej=h rn:=M.vA (j+1) (d rn)
   refine⟨?_,ej,rfl,nf⟩
   intro hsz
   have D1:M.σ.SameCycle qk ej:=((qa M.σ ej qk).mp hsz).symm
   obtain⟨m,_,hm⟩:=q2 M.σ D1
   have Xl:=(M.qt qk).1
   have Xc : ∀ q : ℕ,(M.σ ^ (k * q)) qk=qk:=by
    intro q;induction q with
    | zero=>simp
    | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Xl,ih]
   have Wy:d (m % k)=ej:=by
    dsimp[d];rw[← hm]
    conv_rhs=>rw[← Nat.div_add_mod m k,add_comm,pow_add,m9,Xc]
   have dN:m % k < k:=Nat.mod_lt m (by omega)
   have vX:h (m % k)=h rn:=by dsimp[h];rw[Wy,nf]
   have Ky:m % k=rn:=by
    by_contra Ws
    rcases lt_or_gt_of_ne Ws with Xh | Zb
    · exact eX M Xb zl h3conn qk Xh w6 vX
    · exact eX M Xb zl h3conn qk Zb dN vX.symm
   rw[Ky] at Wy
   exact (M.q5 (d rn)).2 (j+1) (by omega) (by omega) Wy.symm
  have rY:M.src ((M.φ ^ 1) (d rn))=w rn:=by simp[M.src_φ,w]
  have Qq:(M.φ ^ (L - 1)) (d rn)=M.α (d r.1):=by
   apply M.φ.injective
   rw[← m9,← pow_succ',show L - 1+1=L by omega,
    (M.q5 (d rn)).1,Tn]
   change M.σ (d r.1)=M.σ (M.α (M.α (d r.1)))
   rw[M.α_sq]
  have R6:M.src ((M.φ ^ (L - 1)) (d rn))=w r.1:=by rw[Qq];rfl
  have tB:M.src ((M.φ ^ (L - 2+1)) (d rn))=w r.1:=by
   rw[show L - 2+1=L - 1 by omega];exact R6
  have fT:w rn ∈ S rn:=rY ▸ V1 0 (by omega)
  have rD:w r.1 ∈ S rn:=tB ▸ V1 (L - 2) (by omega)
  have Kp : ∀ j : ℕ,(hj:j < L - 1) →
    (M.graph.induce (S rn)).Reachable ⟨w rn,fT⟩
     ⟨M.src ((M.φ ^ (j+1)) (d rn)),V1 j hj⟩:=by
   intro j;induction j with
   | zero =>
    intro hj
    have:(⟨M.src ((M.φ ^ 1) (d rn)),V1 0 hj⟩:S rn)=⟨w rn,fT⟩ :=
     Subtype.ext rY
    rw[this]
   | succ j ih =>
    intro hj
    let g1:=(M.φ ^ (j+1)) (d rn)
    have Ld:M.dst g1=M.src ((M.φ ^ (j+2)) (d rn)):=by
     rw[← M.src_φ g1]
     change M.src (M.φ ((M.φ ^ (j+1)) (d rn))) = _
     rw[← m9,← pow_succ']
    by_cases tE:M.src g1=M.src ((M.φ ^ (j+2)) (d rn))
    ·
     have Wr:(⟨M.src ((M.φ ^ (j+2)) (d rn)),V1 (j+1) hj⟩:S rn) =
       ⟨M.src g1,V1 j (by omega)⟩:=Subtype.ext tE.symm
     rw[Wr];exact ih (by omega)
    ·
     have Dx:(M.graph.induce (S rn)).Adj
       ⟨M.src g1,V1 j (by omega)⟩
       ⟨M.src ((M.φ ^ (j+2)) (d rn)),V1 (j+1) hj⟩ :=
      ⟨tE,g1,rfl,Ld⟩
     exact (ih (by omega)).trans Dx.reachable
  have rL:=Kp (L - 2) (by omega)
  have Be:(⟨M.src ((M.φ ^ (L - 2+1)) (d rn)),V1 (L - 2) (by omega)⟩:S rn) =
    ⟨w r.1,rD⟩:=Subtype.ext tB
  rw[Be] at rL
  exact⟨rD,fT,rL.symm⟩
 have hS : ∀ r:Fin k,
   let rn:=(r.1+1) % k
   ∃ Ir:Set M.Vert,
    Ir ⊆ S rn ∧ w rn ∉ Ir ∧ w r.1 ∈ Ir ∧
    (M.graph.induce Ir).Connected ∧ (∃ u ∈ Ir,M.graph.Adj u (w rn)):=by
  intro r
  let rn:=(r.1+1) % k
  have w6:rn < k:=Nat.mod_lt _ (by omega)
  have yL:r.1≠rn:=by
   dsimp only[rn]
   by_cases Xh:r.1+1 < k
   · rw[Nat.mod_eq_of_lt Xh];omega
   · rw[show r.1+1=k by omega,Nat.mod_self];omega
  have lN:w r.1≠w rn:=fun h=>yL (z2 M zl qk r.2 w6 h)
  obtain⟨Zh,Zq,⟨wk⟩⟩:=bQ r
  let p:=wk.bypass
  have zT:p.IsPath:=Walk.bypass_isPath wk
  have Jg:(⟨w r.1,Zh⟩:S rn)≠⟨w rn,Zq⟩:=fun h=>lN (congrArg Subtype.val h)
  obtain⟨Hl,Cj,K7,Ai,Ch⟩:=Cx Jg p zT
  let vh:Set (S rn):={ x:S rn | x ∈ p.support ∧ x≠⟨w rn,Zq⟩ }
  let Ir:Set M.Vert:=Subtype.val '' vh
  refine⟨Ir,?_,?_,⟨⟨w r.1,Zh⟩,Hl,rfl⟩,?_,K7.1,⟨K7,Ai,rfl⟩,Ch⟩
  · rintro _ ⟨x,_,rfl⟩;exact x.2
  ·
   rintro⟨x,⟨_,L2⟩,hxeq⟩
   exact L2 (Subtype.ext hxeq)
  ·
   let Yp:(M.graph.induce (S rn)).induce vh ≃g M.graph.induce Ir :=
    {
     toFun:=fun x=>⟨x.1.1,x.1,x.2,rfl⟩
     invFun:=fun y=>⟨y.2.choose,y.2.choose_spec.1⟩
     left_inv:=fun x=>Subtype.ext (Subtype.ext
      (Exists.choose_spec (⟨x.1,x.2,rfl⟩ : ∃ z ∈ vh,z.1=x.1.1)).2)
     right_inv:=fun y=>Subtype.ext y.2.choose_spec.2
     map_rel_iff' := by
      intro a b
      exact Iff.rfl }
   exact Yp.connected_iff.mp Cj
 choose I V8 using hS
 refine⟨I,?_,?_,?_,?_,?_⟩
 ·
  intro r hz
  exact ((V8 r).1 hz).1 rfl
 ·
  intro r
  exact (V8 r).2.2.1
 ·
  intro r s hrs
  rw[Set.disjoint_left]
  intro v hvr hvs
  let rn:=(r.1+1) % k
  let sn:=(s.1+1) % k
  have Ul:r.1 < k:=r.2
  have dN:s.1 < k:=s.2
  have w6:rn < k:=Nat.mod_lt _ (by omega)
  have wX:sn < k:=Nat.mod_lt _ (by omega)
  have Hs:rn≠sn:=by
   intro Wq
   dsimp only[rn,sn] at Wq
   apply hrs;apply Fin.ext
   by_cases h1:r.1+1 < k <;> by_cases h2:s.1+1 < k
   · rw[Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at Wq;omega
   · rw[Nat.mod_eq_of_lt h1,show s.1+1=k by omega,Nat.mod_self] at Wq;omega
   · rw[show r.1+1=k by omega,Nat.mod_self,Nat.mod_eq_of_lt h2] at Wq;omega
   · omega
  have y5:v ∈ S rn:=(V8 r).1 hvr
  have eH:v ∈ S sn:=(V8 s).1 hvs
  have kT:v≠w rn:=fun h=>(V8 r).2.1 (h ▸ hvr)
  have wN:v≠w sn:=fun h=>(V8 s).2.1 (h ▸ hvs)
  rcases lt_or_gt_of_ne Hs with Xh | Zb
  ·
   rcases gW M Xb zl h3conn qk Xh wX y5.1 y5.2 eH.2 with
    ⟨_,rfl⟩ | ⟨_,_,rfl⟩
   · exact kT rfl
   ·
    have Si:sn=k - 1:=by
     rcases gW M Xb zl h3conn qk Xh wX y5.1 y5.2 eH.2 with
      ⟨_,h'⟩ | ⟨_,hsn',_⟩
     · exact (kT h').elim
     · exact hsn'
    exact wN (congrArg w Si.symm)
  ·
   rcases gW M Xb zl h3conn qk Zb w6 eH.1 eH.2 y5.2 with
    ⟨_,rfl⟩ | ⟨h0,hrn',rfl⟩
   · exact wN rfl
   · exact kT (congrArg w hrn'.symm)
 · intro r;exact (V8 r).2.2.2.1
 ·
  intro r
  obtain⟨u,hu,hadj⟩:=(V8 r).2.2.2.2
  let nV:Fin k:=⟨(r.1+1) % k,Nat.mod_lt _ (M.z8 _)⟩
  exact⟨u,hu,w nV.1,(V8 nV).2.2.1,hadj⟩
end
end A6
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
lemma Lv {V:Type} {G:SimpleGraph V} {C4 F0:Set V}
  (m5:(G.induce C4).Connected) (Ca:(G.induce F0).Connected)
  (hadj : ∃ u ∈ C4,∃ v ∈ F0,G.Adj u v) :
  (G.induce (C4∪F0)).Connected:=by
 obtain⟨K7,P9,A9,t1,Ri⟩:=hadj
 have:Nonempty (C4∪F0:Set V):=⟨⟨K7,Or.inl P9⟩⟩
 let w8:G.induce C4 →g G.induce (C4∪F0):=⟨fun x=>⟨x.1,Or.inl x.2⟩,fun h=>h⟩
 let t2:G.induce F0 →g G.induce (C4∪F0):=⟨fun x=>⟨x.1,Or.inr x.2⟩,fun h=>h⟩
 have Ge:(G.induce (C4∪F0)).Reachable ⟨K7,Or.inl P9⟩ ⟨A9,Or.inr t1⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce (C4∪F0)).Adj ⟨K7,Or.inl P9⟩ ⟨A9,Or.inr t1⟩ from Ri)
 have N5 : ∀ z:(C4∪F0:Set V),(G.induce (C4∪F0)).Reachable ⟨K7,Or.inl P9⟩ z:=by
  rintro⟨z,hz | hz⟩
  · exact Reachable.map w8 (m5.preconnected ⟨K7,P9⟩ ⟨z,hz⟩)
  · exact Ge.trans (Reachable.map t2 (Ca.preconnected ⟨A9,t1⟩ ⟨z,hz⟩))
 exact⟨fun a b=>(N5 a).symm.trans (N5 b)⟩
def Y2 {V:Type} (k : ℕ) (hk:0 < k) (I:Fin k → Set V) (s : ℕ) : ℕ → Set V
 | 0=>I ⟨s % k,Nat.mod_lt _ hk⟩
 | m+1=>Y2 k hk I s m∪I ⟨(s+m+1) % k,Nat.mod_lt _ hk⟩
lemma kE {V:Type} (k : ℕ) (hk:0 < k) (I:Fin k → Set V) (s m : ℕ) (v:V) :
  v ∈ Y2 k hk I s m ↔ ∃ j ≤ m,v ∈ I ⟨(s+j) % k,Nat.mod_lt _ hk⟩:=by
 induction m with
 | zero =>
  simp only[Y2,Nat.le_zero,exists_eq_left,add_zero]
 | succ m ih =>
  simp only[Y2,Set.mem_union,ih]
  constructor
  ·
   rintro (⟨j,hjm,hj⟩ | xr)
   · exact⟨j,by omega,hj⟩
   · exact⟨m+1,le_rfl,by simpa[Nat.add_assoc] using xr⟩
  ·
   rintro⟨j,hj,hv⟩
   by_cases Xh:j ≤ m
   · exact Or.inl ⟨j,Xh,hv⟩
   ·
    have Yh:j=m+1:=by omega
    subst Yh
    exact Or.inr (by simpa[Nat.add_assoc] using hv)
lemma b5 {V:Type} {G:SimpleGraph V} {k : ℕ} (hk:0 < k)
  (I:Fin k → Set V)
  (B2 : ∀ r:Fin k,(G.induce (I r)).Connected)
  (zs : ∀ r:Fin k,∃ u ∈ I r,∃ v ∈ I ⟨(r.1+1) % k,Nat.mod_lt _ hk⟩,G.Adj u v)
  (s m : ℕ) :
  (G.induce (Y2 k hk I s m)).Connected:=by
 induction m with
 | zero=>exact B2 ⟨s % k,Nat.mod_lt _ hk⟩
 | succ m ih =>
  apply Lv ih (B2 ⟨(s+m+1) % k,Nat.mod_lt _ hk⟩)
  let J4:Fin k:=⟨(s+m) % k,Nat.mod_lt _ hk⟩
  obtain⟨u,hu,v,hv,Wz⟩:=zs J4
  have hJ:u ∈ Y2 k hk I s m :=
   (kE k hk I s m u).mpr ⟨m,le_rfl,hu⟩
  have Wy:(J4.1+1) % k=(s+m+1) % k:=by
   dsimp[J4]
   rw[Nat.add_mod,Nat.mod_mod,← Nat.add_mod,Nat.add_assoc]
  have Xj:(⟨(J4.1+1) % k,Nat.mod_lt _ hk⟩:Fin k) =
    ⟨(s+m+1) % k,Nat.mod_lt _ hk⟩:=Fin.ext Wy
  rw[Xj] at hv
  exact⟨u,hJ,v,hv,Wz⟩
def seg {V:Type} (k : ℕ) (hk:0 < k) (I:Fin k → Set V) (a b : ℕ):Set V :=
 Y2 k hk I a (b - 1 - a)
lemma q3 {V:Type} {k : ℕ} (hk:0 < k) (I:Fin k → Set V)
  {a b : ℕ} (Wu:a < b) (hb:b < k) (v:V) :
  v ∈ seg k hk I a b ↔ ∃ r:Fin k,a ≤ r.1 ∧ r.1 < b ∧ v ∈ I r:=by
 rw[seg,kE]
 constructor
 ·
  rintro⟨j,hj,hv⟩
  have Xh:a+j < k:=by omega
  refine⟨⟨a+j,Xh⟩,by simp,by simp;omega,?_⟩
  have Xj:(⟨(a+j) % k,Nat.mod_lt _ hk⟩:Fin k)=⟨a+j,Xh⟩ :=
   Fin.ext (Nat.mod_eq_of_lt Xh)
  rwa[← Xj]
 ·
  rintro⟨r,har,hrb,hv⟩
  refine⟨r.1 - a,by omega,?_⟩
  have Wq:(a+(r.1 - a)) % k=r.1:=by
   rw[show a+(r.1 - a)=r.1 by omega,Nat.mod_eq_of_lt r.2]
  have Xj:(⟨(a+(r.1 - a)) % k,Nat.mod_lt _ hk⟩:Fin k)=r:=Fin.ext Wq
  rwa[Xj]
def k4 {V:Type} (k : ℕ) (hk:0 < k) (I:Fin k → Set V) (c a : ℕ):Set V :=
 Y2 k hk I c ((k - 1 - c)+a)
lemma zp {V:Type} {k : ℕ} (hk:0 < k) (I:Fin k → Set V)
  {c a : ℕ} (hac:a < c) (hc:c < k) (v:V) :
  v ∈ k4 k hk I c a ↔ ∃ r:Fin k,(c ≤ r.1 ∨ r.1 < a) ∧ v ∈ I r:=by
 rw[k4,kE]
 constructor
 ·
  rintro⟨j,hj,hv⟩
  by_cases Xh:c+j < k
  ·
   refine⟨⟨c+j,Xh⟩,Or.inl (by simp),?_⟩
   have Xj:(⟨(c+j) % k,Nat.mod_lt _ hk⟩:Fin k)=⟨c+j,Xh⟩ :=
    Fin.ext (Nat.mod_eq_of_lt Xh)
   rwa[← Xj]
  ·
   have Tc:c+j - k < a:=by omega
   have kA:c+j - k < k:=by omega
   refine⟨⟨c+j - k,kA⟩,Or.inr Tc,?_⟩
   have Wq:(c+j) % k=c+j - k:=by
    conv_lhs=>rw[show c+j=(c+j - k)+k by omega]
    rw[Nat.add_mod_right,Nat.mod_eq_of_lt kA]
   have Xj:(⟨(c+j) % k,Nat.mod_lt _ hk⟩:Fin k)=⟨c+j - k,kA⟩:=Fin.ext Wq
   rwa[← Xj]
 ·
  rintro⟨r,hcr | hra,hv⟩
  ·
   refine⟨r.1 - c,by omega,?_⟩
   have Wq:(c+(r.1 - c)) % k=r.1:=by
    rw[show c+(r.1 - c)=r.1 by omega,Nat.mod_eq_of_lt r.2]
   have Xj:(⟨(c+(r.1 - c)) % k,Nat.mod_lt _ hk⟩:Fin k)=r:=Fin.ext Wq
   rwa[Xj]
  ·
   refine⟨(k - c)+r.1,by omega,?_⟩
   have Wq:(c+((k - c)+r.1)) % k=r.1:=by
    rw[show c+((k - c)+r.1)=r.1+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt r.2]
   have Xj:(⟨(c+((k - c)+r.1)) % k,Nat.mod_lt _ hk⟩:Fin k)=r:=Fin.ext Wq
   rwa[Xj]
lemma t9 {V:Type} {G:SimpleGraph V} {k : ℕ} (hk:0 < k)
  (I:Fin k → Set V)
  (zs : ∀ r:Fin k,∃ u ∈ I r,∃ v ∈ I ⟨(r.1+1) % k,Nat.mod_lt _ hk⟩,G.Adj u v)
  {a b : ℕ} (Wu:a < b) (hb:b < k) :
  ∃ u ∈ seg k hk I a b,∃ v ∈ I ⟨b,hb⟩,G.Adj u v:=by
 let Q5:Fin k:=⟨b - 1,by omega⟩
 obtain⟨u,hu,v,hv,Wz⟩:=zs Q5
 have yB:u ∈ seg k hk I a b :=
  (q3 hk I Wu hb u).mpr ⟨Q5,by dsimp[Q5];omega,by dsimp[Q5];omega,hu⟩
 have Xj:(⟨(Q5.1+1) % k,Nat.mod_lt _ hk⟩:Fin k)=⟨b,hb⟩:=by
  apply Fin.ext;dsimp[Q5]
  rw[show b - 1+1=b by omega,Nat.mod_eq_of_lt hb]
 rw[Xj] at hv
 exact⟨u,yB,v,hv,Wz⟩
lemma sM {V:Type} {G:SimpleGraph V} {k : ℕ} (hk:0 < k)
  (I:Fin k → Set V)
  (zs : ∀ r:Fin k,∃ u ∈ I r,∃ v ∈ I ⟨(r.1+1) % k,Nat.mod_lt _ hk⟩,G.Adj u v)
  {c a : ℕ} (hac:a < c) (hc:c < k) :
  ∃ u ∈ k4 k hk I c a,∃ v ∈ I ⟨a,by omega⟩,G.Adj u v:=by
 let x7 : ℕ := if a=0 then k - 1 else a - 1
 have Ej:x7 < k:=by dsimp[x7];split_ifs <;> omega
 let Q5:Fin k:=⟨x7,Ej⟩
 obtain⟨u,hu,v,hv,Wz⟩:=zs Q5
 have Su:u ∈ k4 k hk I c a:=by
  refine (zp hk I hac hc u).mpr ⟨Q5,?_,hu⟩
  dsimp[Q5,x7]
  split_ifs with kd
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
 have Xj:(⟨(Q5.1+1) % k,Nat.mod_lt _ hk⟩:Fin k)=⟨a,by omega⟩:=by
  apply Fin.ext;dsimp[Q5,x7]
  split_ifs with kd
  · rw[kd,show k - 1+1=k by omega,Nat.mod_self]
  · rw[show a - 1+1=a by omega,Nat.mod_eq_of_lt (by omega)]
 rw[Xj] at hv
 exact⟨u,Su,v,hv,Wz⟩
lemma Cw {V:Type} {G:SimpleGraph V} {x y:V} (hadj:G.Adj x y)
  {k : ℕ} (ya:3 ≤ k) (I:Fin k → Set V)
  (L6 : ∀ r:Fin k,x ∉ I r ∧ y ∉ I r)
  (F1 : ∀ r s:Fin k,r≠s → Disjoint (I r) (I s))
  (B2 : ∀ r:Fin k,(G.induce (I r)).Connected)
  (zs : ∀ r:Fin k,∃ u ∈ I r,∃ v ∈ I ⟨(r.1+1) % k,Nat.mod_lt _ (by omega)⟩,G.Adj u v)
  (E7 E4 D5:Fin k) (Xq:E7.1 < E4.1) (Yg:E4.1 < D5.1)
  (Xi : ∃ u ∈ I E7,G.Adj x u) (Xu : ∃ u ∈ I E7,G.Adj y u)
  (Yj : ∃ u ∈ I E4,G.Adj x u) (yv : ∃ u ∈ I E4,G.Adj y u)
  (hx3 : ∃ u ∈ I D5,G.Adj x u) (hy3 : ∃ u ∈ I D5,G.Adj y u) :
  IsMinor K5 G:=by
 have Xg:0 < k:=by omega
 have ws:E7.1 < D5.1:=lt_trans Xq Yg
 let L9:=seg k Xg I E7.1 E4.1
 let N3:=seg k Xg I E4.1 D5.1
 let N0:=k4 k Xg I D5.1 E7.1
 have P6:I E7 ⊆ L9:=fun v hv =>
  (q3 Xg I Xq E4.2 v).mpr ⟨E7,le_rfl,Xq,hv⟩
 have N8:I E4 ⊆ N3:=fun v hv =>
  (q3 Xg I Yg D5.2 v).mpr ⟨E4,le_rfl,Yg,hv⟩
 have N7:I D5 ⊆ N0:=fun v hv =>
  (zp Xg I ws D5.2 v).mpr ⟨D5,Or.inl le_rfl,hv⟩
 have V6:x ∉ L9 ∧ y ∉ L9:=by
  constructor <;> intro h
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Xq E4.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Xq E4.2 y).mp h;exact (L6 r).2 hr
 have V0:x ∉ N3 ∧ y ∉ N3:=by
  constructor <;> intro h
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Yg D5.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Yg D5.2 y).mp h;exact (L6 r).2 hr
 have X3:x ∉ N0 ∧ y ∉ N0:=by
  constructor <;> intro h
  · obtain⟨r,_,hr⟩:=(zp Xg I ws D5.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,hr⟩:=(zp Xg I ws D5.2 y).mp h;exact (L6 r).2 hr
 have u5:Disjoint L9 N3:=by
  rw[Set.disjoint_left];intro v Zr Zy
  obtain⟨r,_,yc,hvr⟩:=(q3 Xg I Xq E4.2 v).mp Zr
  obtain⟨s,Zl,_,hvs⟩:=(q3 Xg I Yg D5.2 v).mp Zy
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have v0:Disjoint L9 N0:=by
  rw[Set.disjoint_left];intro v Zr hv3
  obtain⟨r,Ys,yc,hvr⟩:=(q3 Xg I Xq E4.2 v).mp Zr
  obtain⟨s,hs,hvs⟩:=(zp Xg I ws D5.2 v).mp hv3
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have y3:Disjoint N3 N0:=by
  rw[Set.disjoint_left];intro v Zy hv3
  obtain⟨r,Ys,yc,hvr⟩:=(q3 Xg I Yg D5.2 v).mp Zy
  obtain⟨s,hs,hvs⟩:=(zp Xg I ws D5.2 v).mp hv3
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 let B:Fin 5 → Set V
  | 0=>{x}
  | 1=>{y}
  | 2=>L9
  | 3=>N3
  | 4=>N0
 have u6 : ∀ z:V,(G.induce ({z}:Set V)).Connected:=fun z=>by
  have:Nonempty ({z}:Set V):=⟨⟨z,rfl⟩⟩
  exact⟨fun a b=>by
   have ha:a=⟨z,rfl⟩:=Subtype.ext a.2
   have hb:b=⟨z,rfl⟩:=Subtype.ext b.2
   rw[ha,hb]⟩
 obtain⟨ux1,hux1,hax1⟩:=Xi
 obtain⟨uy1,huy1,hay1⟩:=Xu
 obtain⟨ux2,hux2,hax2⟩:=Yj
 obtain⟨uy2,huy2,hay2⟩:=yv
 obtain⟨ux3,hux3,hax3⟩:=hx3
 obtain⟨uy3,huy3,hay3⟩:=hy3
 obtain⟨c12,hc12,d12,hd12,hadj12⟩:=t9 Xg I zs Xq E4.2
 obtain⟨c23,hc23,d23,hd23,hadj23⟩:=t9 Xg I zs Yg D5.2
 obtain⟨c31,hc31,d31,hd31,hadj31⟩:=sM Xg I zs ws D5.2
 refine⟨B,?_,?_,?_,?_⟩
 ·
  intro i
  fin_cases i
  · exact⟨x,rfl⟩
  · exact⟨y,rfl⟩
  · exact⟨ux1,P6 hux1⟩
  · exact⟨ux2,N8 hux2⟩
  · exact⟨ux3,N7 hux3⟩
 ·
  intro i j hij
  have T5:x≠y:=hadj.ne
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals first
   | exact Set.disjoint_singleton_left.mpr (fun h=>T5 h)
   | exact Set.disjoint_singleton_left.mpr (fun h=>T5 h.symm)
   | exact Set.disjoint_singleton_left.mpr V6.1
   | exact Set.disjoint_singleton_right.mpr V6.1
   | exact Set.disjoint_singleton_left.mpr V6.2
   | exact Set.disjoint_singleton_right.mpr V6.2
   | exact Set.disjoint_singleton_left.mpr V0.1
   | exact Set.disjoint_singleton_right.mpr V0.1
   | exact Set.disjoint_singleton_left.mpr V0.2
   | exact Set.disjoint_singleton_right.mpr V0.2
   | exact Set.disjoint_singleton_left.mpr X3.1
   | exact Set.disjoint_singleton_right.mpr X3.1
   | exact Set.disjoint_singleton_left.mpr X3.2
   | exact Set.disjoint_singleton_right.mpr X3.2
   | exact u5 | exact u5.symm
   | exact v0 | exact v0.symm
   | exact y3 | exact y3.symm
 ·
  intro i
  fin_cases i
  · exact u6 x
  · exact u6 y
  · exact b5 Xg I B2 zs E7.1 (E4.1 - 1 - E7.1)
  · exact b5 Xg I B2 zs E4.1 (D5.1 - 1 - E4.1)
  · exact b5 Xg I B2 zs D5.1 ((k - 1 - D5.1)+E7.1)
 ·
  intro i j hij
  have zB:i≠j:=hij.ne
  fin_cases i <;> fin_cases j <;> try exact (zB rfl).elim
  · exact⟨x,rfl,y,rfl,hadj⟩
  · exact⟨x,rfl,ux1,P6 hux1,hax1⟩
  · exact⟨x,rfl,ux2,N8 hux2,hax2⟩
  · exact⟨x,rfl,ux3,N7 hux3,hax3⟩
  · exact⟨y,rfl,x,rfl,hadj.symm⟩
  · exact⟨y,rfl,uy1,P6 huy1,hay1⟩
  · exact⟨y,rfl,uy2,N8 huy2,hay2⟩
  · exact⟨y,rfl,uy3,N7 huy3,hay3⟩
  · exact⟨ux1,P6 hux1,x,rfl,hax1.symm⟩
  · exact⟨uy1,P6 huy1,y,rfl,hay1.symm⟩
  · exact⟨c12,hc12,d12,N8 hd12,hadj12⟩
  · exact⟨d31,P6 hd31,c31,hc31,hadj31.symm⟩
  · exact⟨ux2,N8 hux2,x,rfl,hax2.symm⟩
  · exact⟨uy2,N8 huy2,y,rfl,hay2.symm⟩
  · exact⟨d12,N8 hd12,c12,hc12,hadj12.symm⟩
  · exact⟨c23,hc23,d23,N7 hd23,hadj23⟩
  · exact⟨ux3,N7 hux3,x,rfl,hax3.symm⟩
  · exact⟨uy3,N7 huy3,y,rfl,hay3.symm⟩
  · exact⟨c31,hc31,d31,P6 hd31,hadj31⟩
  · exact⟨d23,N7 hd23,c23,hc23,hadj23.symm⟩
lemma nL {V:Type} {G:SimpleGraph V} {x y:V} (hadj:G.Adj x y)
  {k : ℕ} (ya:3 ≤ k) (I:Fin k → Set V)
  (L6 : ∀ r:Fin k,x ∉ I r ∧ y ∉ I r)
  (F1 : ∀ r s:Fin k,r≠s → Disjoint (I r) (I s))
  (B2 : ∀ r:Fin k,(G.induce (I r)).Connected)
  (zs : ∀ r:Fin k,∃ u ∈ I r,∃ v ∈ I ⟨(r.1+1) % k,Nat.mod_lt _ (by omega)⟩,G.Adj u v)
  (D0 B8 B7 B4:Fin k) (Xq:D0.1 < B8.1) (Yg:B8.1 < B7.1) (h34:B7.1 < B4.1)
  (Xi : ∃ u ∈ I D0,G.Adj x u) (yv : ∃ u ∈ I B8,G.Adj y u)
  (hx3 : ∃ u ∈ I B7,G.Adj x u) (hy4 : ∃ u ∈ I B4,G.Adj y u) :
  IsMinor K33 G:=by
 have Xg:0 < k:=by omega
 have xe:D0.1 < B4.1:=lt_trans (lt_trans Xq Yg) h34
 let L9:=seg k Xg I D0.1 B8.1
 let N3:=seg k Xg I B8.1 B7.1
 let N0:=seg k Xg I B7.1 B4.1
 let e4:=k4 k Xg I B4.1 D0.1
 have P6:I D0 ⊆ L9:=fun v hv =>
  (q3 Xg I Xq B8.2 v).mpr ⟨D0,le_rfl,Xq,hv⟩
 have N8:I B8 ⊆ N3:=fun v hv =>
  (q3 Xg I Yg B7.2 v).mpr ⟨B8,le_rfl,Yg,hv⟩
 have N7:I B7 ⊆ N0:=fun v hv =>
  (q3 Xg I h34 B4.2 v).mpr ⟨B7,le_rfl,h34,hv⟩
 have y6:I B4 ⊆ e4:=fun v hv =>
  (zp Xg I xe B4.2 v).mpr ⟨B4,Or.inl le_rfl,hv⟩
 have V6:x ∉ L9 ∧ y ∉ L9:=by
  constructor <;> intro h
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Xq B8.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Xq B8.2 y).mp h;exact (L6 r).2 hr
 have V0:x ∉ N3 ∧ y ∉ N3:=by
  constructor <;> intro h
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Yg B7.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I Yg B7.2 y).mp h;exact (L6 r).2 hr
 have X3:x ∉ N0 ∧ y ∉ N0:=by
  constructor <;> intro h
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I h34 B4.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,_,hr⟩:=(q3 Xg I h34 B4.2 y).mp h;exact (L6 r).2 hr
 have cC:x ∉ e4 ∧ y ∉ e4:=by
  constructor <;> intro h
  · obtain⟨r,_,hr⟩:=(zp Xg I xe B4.2 x).mp h;exact (L6 r).1 hr
  · obtain⟨r,_,hr⟩:=(zp Xg I xe B4.2 y).mp h;exact (L6 r).2 hr
 have u5:Disjoint L9 N3:=by
  rw[Set.disjoint_left];intro v Zr Zy
  obtain⟨r,_,_,hvr⟩:=(q3 Xg I Xq B8.2 v).mp Zr
  obtain⟨s,_,_,hvs⟩:=(q3 Xg I Yg B7.2 v).mp Zy
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have v0:Disjoint L9 N0:=by
  rw[Set.disjoint_left];intro v Zr hv3
  obtain⟨r,_,_,hvr⟩:=(q3 Xg I Xq B8.2 v).mp Zr
  obtain⟨s,_,_,hvs⟩:=(q3 Xg I h34 B4.2 v).mp hv3
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have qV:Disjoint L9 e4:=by
  rw[Set.disjoint_left];intro v Zr wy
  obtain⟨r,_,_,hvr⟩:=(q3 Xg I Xq B8.2 v).mp Zr
  obtain⟨s,_,hvs⟩:=(zp Xg I xe B4.2 v).mp wy
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have y3:Disjoint N3 N0:=by
  rw[Set.disjoint_left];intro v Zy hv3
  obtain⟨r,_,_,hvr⟩:=(q3 Xg I Yg B7.2 v).mp Zy
  obtain⟨s,_,_,hvs⟩:=(q3 Xg I h34 B4.2 v).mp hv3
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have rN:Disjoint N3 e4:=by
  rw[Set.disjoint_left];intro v Zy wy
  obtain⟨r,_,_,hvr⟩:=(q3 Xg I Yg B7.2 v).mp Zy
  obtain⟨s,_,hvs⟩:=(zp Xg I xe B4.2 v).mp wy
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 have sC:Disjoint N0 e4:=by
  rw[Set.disjoint_left];intro v hv3 wy
  obtain⟨r,_,_,hvr⟩:=(q3 Xg I h34 B4.2 v).mp hv3
  obtain⟨s,_,hvs⟩:=(zp Xg I xe B4.2 v).mp wy
  exact Set.disjoint_left.mp (F1 r s (fun h=>by subst h;omega)) hvr hvs
 let B:Fin 3 ⊕ Fin 3 → Set V
  | Sum.inl 0=>{x}
  | Sum.inl 1=>N3
  | Sum.inl 2=>e4
  | Sum.inr 0=>{y}
  | Sum.inr 1=>L9
  | Sum.inr 2=>N0
 have u6 : ∀ z:V,(G.induce ({z}:Set V)).Connected:=fun z=>by
  have:Nonempty ({z}:Set V):=⟨⟨z,rfl⟩⟩
  exact⟨fun a b=>by
   have ha:a=⟨z,rfl⟩:=Subtype.ext a.2
   have hb:b=⟨z,rfl⟩:=Subtype.ext b.2
   rw[ha,hb]⟩
 obtain⟨ux1,hux1,hax1⟩:=Xi
 obtain⟨uy2,huy2,hay2⟩:=yv
 obtain⟨ux3,hux3,hax3⟩:=hx3
 obtain⟨uy4,huy4,hay4⟩:=hy4
 obtain⟨c12,hc12,d12,hd12,hadj12⟩:=t9 Xg I zs Xq B8.2
 obtain⟨c23,hc23,d23,hd23,hadj23⟩:=t9 Xg I zs Yg B7.2
 obtain⟨c34,hc34,d34,hd34,hadj34⟩:=t9 Xg I zs h34 B4.2
 obtain⟨c41,hc41,d41,hd41,hadj41⟩:=sM Xg I zs xe B4.2
 refine⟨B,?_,?_,?_,?_⟩
 ·
  rintro (a | b)
  ·
   fin_cases a
   · exact⟨x,rfl⟩
   · exact⟨uy2,N8 huy2⟩
   · exact⟨uy4,y6 huy4⟩
  ·
   fin_cases b
   · exact⟨y,rfl⟩
   · exact⟨ux1,P6 hux1⟩
   · exact⟨ux3,N7 hux3⟩
 ·
  have T5:x≠y:=hadj.ne
  rintro (a | a) (b | b) Wu
  ·
   fin_cases a <;> fin_cases b <;> try exact (Wu rfl).elim
   all_goals first
    | exact Set.disjoint_singleton_left.mpr V0.1
    | exact Set.disjoint_singleton_right.mpr V0.1
    | exact Set.disjoint_singleton_left.mpr cC.1
    | exact Set.disjoint_singleton_right.mpr cC.1
    | exact rN | exact rN.symm
  ·
   fin_cases a <;> fin_cases b
   all_goals first
    | exact Set.disjoint_singleton_left.mpr (fun h=>T5 h)
    | exact Set.disjoint_singleton_left.mpr V6.1
    | exact Set.disjoint_singleton_left.mpr X3.1
    | exact Set.disjoint_singleton_right.mpr V0.2
    | exact Set.disjoint_singleton_right.mpr cC.2
    | exact u5.symm | exact y3 | exact qV.symm | exact sC.symm
  ·
   fin_cases a <;> fin_cases b
   all_goals first
    | exact Set.disjoint_singleton_left.mpr (fun h=>T5 h.symm)
    | exact Set.disjoint_singleton_right.mpr V6.1
    | exact Set.disjoint_singleton_right.mpr X3.1
    | exact Set.disjoint_singleton_left.mpr V0.2
    | exact Set.disjoint_singleton_left.mpr cC.2
    | exact u5 | exact y3.symm | exact qV | exact sC
  ·
   fin_cases a <;> fin_cases b <;> try exact (Wu rfl).elim
   all_goals first
    | exact Set.disjoint_singleton_left.mpr V6.2
    | exact Set.disjoint_singleton_right.mpr V6.2
    | exact Set.disjoint_singleton_left.mpr X3.2
    | exact Set.disjoint_singleton_right.mpr X3.2
    | exact v0 | exact v0.symm
 ·
  rintro (a | b)
  ·
   fin_cases a
   · exact u6 x
   · exact b5 Xg I B2 zs B8.1 (B7.1 - 1 - B8.1)
   · exact b5 Xg I B2 zs B4.1 ((k - 1 - B4.1)+D0.1)
  ·
   fin_cases b
   · exact u6 y
   · exact b5 Xg I B2 zs D0.1 (B8.1 - 1 - D0.1)
   · exact b5 Xg I B2 zs B7.1 (B4.1 - 1 - B7.1)
 ·
  rintro (a | a) (b | b) Wu
  · simp[K33] at Wu
  ·
   fin_cases a <;> fin_cases b
   · exact⟨x,rfl,y,rfl,hadj⟩
   · exact⟨x,rfl,ux1,P6 hux1,hax1⟩
   · exact⟨x,rfl,ux3,N7 hux3,hax3⟩
   · exact⟨uy2,N8 huy2,y,rfl,hay2.symm⟩
   · exact⟨d12,N8 hd12,c12,hc12,hadj12.symm⟩
   · exact⟨c23,hc23,d23,N7 hd23,hadj23⟩
   · exact⟨uy4,y6 huy4,y,rfl,hay4.symm⟩
   · exact⟨c41,hc41,d41,P6 hd41,hadj41⟩
   · exact⟨d34,y6 hd34,c34,hc34,hadj34.symm⟩
  ·
   fin_cases a <;> fin_cases b
   · exact⟨y,rfl,x,rfl,hadj.symm⟩
   · exact⟨y,rfl,uy2,N8 huy2,hay2⟩
   · exact⟨y,rfl,uy4,y6 huy4,hay4⟩
   · exact⟨ux1,P6 hux1,x,rfl,hax1.symm⟩
   · exact⟨c12,hc12,d12,N8 hd12,hadj12⟩
   · exact⟨d41,P6 hd41,c41,hc41,hadj41.symm⟩
   · exact⟨ux3,N7 hux3,x,rfl,hax3.symm⟩
   · exact⟨d23,N7 hd23,c23,hc23,hadj23.symm⟩
   · exact⟨c34,hc34,d34,y6 hd34,hadj34⟩
  · simp[K33] at Wu
end
end A6
namespace A1.DartMap
noncomputable section
open scoped Classical
open A1.PermCycles
private lemma gZ {A:Type} [Fintype A] (π : Equiv.Perm A)
  {a b:A} {P : ℕ} (hP:0 < P) (Xl:(π ^ P) a=a) (hs : π.SameCycle a b) :
  ∃ j < P,(π ^ j) a=b:=by
 obtain⟨n,_,hn⟩:=q2 π hs
 have Xc : ∀ q : ℕ,(π ^ (P * q)) a=a:=by
  intro q;induction q with
  | zero=>simp
  | succ q ih=>rw[Nat.mul_succ,pow_add,m9,Xl,ih]
 refine⟨n % P,Nat.mod_lt n hP,?_⟩
 rw[← hn]
 conv_rhs=>rw[← Nat.div_add_mod n P,add_comm,pow_add,m9,Xc]
def S1 {D:Type} (M:DartMap D) (qe qq:D):DartMap (Option (Option D)) where
 α := (M.qg qe qq).α
 σ := qc (qc M.σ qe) (some qq) * Equiv.swap none (some none)
 α_sq:=(M.qg qe qq).α_sq
 α_ne:=(M.qg qe qq).α_ne
lemma cT {D:Type} (M:DartMap D) (qe qq:D) (Ws:qe≠qq) :
  (M.S1 qe qq).φ = qc (qc M.φ qe) (some qq):=by
 apply Equiv.ext;intro o
 rcases o with _ | (_ | x)
 · simp[φ,S1,qg,qc]
 · simp[φ,S1,qg,qc,Ws]
 ·
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) (some (some (M.α x)))) =
   (qc (qc M.φ qe) (some qq)) (some (some x))
  have wq:Equiv.swap (none:Option (Option D)) (some none) (some (some (M.α x))) =
    some (some (M.α x)):=m7 (by simp) (by simp)
  rw[wq]
  dsimp only[qc]
  by_cases h1:M.σ (M.α x)=qe
  ·
   have hφ1:M.φ x=qe:=h1
   simp[h1,hφ1]
  ·
   have hφ1:M.φ x≠qe:=h1
   by_cases h2:M.σ (M.α x)=qq
   ·
    have hφ2:M.φ x=qq:=h2
    simp[h2,hφ2]
   ·
    have hφ2:M.φ x≠qq:=h2
    simp[h1,hφ1,h2,hφ2];rfl
lemma Gw {D:Type} [Fintype D] (M:DartMap D) (qe qq:D) :
  (M.S1 qe qq).E=M.E+1:=by
 have h1:=M.H6
 have h2:=(M.S1 qe qq).H6
 have E5:Fintype.card (Option (Option D))=Fintype.card D+2:=by simp
 omega
lemma Fy {D:Type} [Fintype D] (M:DartMap D) (qe qq:D) (Ws:qe≠qq) :
  (M.S1 qe qq).F=M.F:=by
 change qp (M.S1 qe qq).φ = qp M.φ
 rw[M.cT qe qq Ws,zc,zc]
lemma Hu {D:Type} [Fintype D] (M:DartMap D) (qe qq:D)
  (_hne:qe≠qq) (Xp:M.src qe=M.src qq) :
  (M.S1 qe qq).V=M.V+1:=by
 change qp (qc (qc M.σ qe) (some qq) * Equiv.swap none (some none)) =
  qp M.σ + 1
 let π := qc (qc M.σ qe) (some qq)
 have D1 : π.SameCycle none (some none):=by
  have h1 : π.SameCycle none (some (some qq)):=q1 _ (some qq)
  have h2 : π.SameCycle (some none) (some (some qe)):=by
   rw[qn]
   exact q1 M.σ qe
  have Xq : π.SameCycle (some (some qq)) (some (some qe)):=by
   rw[qn,qn]
   exact ((qa M.σ qe qq).mp Xp).symm
  exact (h1.trans Xq).trans h2.symm
 have Yc:=zi π (by simp) D1
 have hπ : qp π = qp M.σ := by
  dsimp[π];rw[zc,zc]
 rw[← hπ]
 convert Yc.symm
lemma Au {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf)
  (qe:D) {A5 : ℕ} (aE:1 ≤ A5) (bE:A5 < M.qs (M.src qe)) :
  let qq:=(M.σ ^ A5) qe
  let M' := M.S1 qe qq
  let z:=M.src qe
  M'.qj ∧ M'.zf ∧ M'.V=M.V+1 ∧
  ∃ (ι : { u:M.Vert // u≠z } → M'.Vert),
   Function.Injective ι ∧
   M'.src none≠M'.src (some none) ∧
   (∀ u,ι u≠M'.src none ∧ ι u≠M'.src (some none)) ∧
   (∀ v:M'.Vert,v=M'.src none ∨ v=M'.src (some none) ∨ ∃ u,v = ι u) ∧
   (∀ x:D,(hx:M.src x≠z) → M'.src (some (some x)) = ι ⟨M.src x,hx⟩) ∧
   M'.graph.Adj (M'.src none) (M'.src (some none)) ∧
   (∀ u:{ u:M.Vert // u≠z },M'.graph.Adj (M'.src none) (ι u) ↔
    ∃ r < A5,u.1=M.dst ((M.σ ^ r) qe)) ∧
   (∀ u:{ u:M.Vert // u≠z },M'.graph.Adj (M'.src (some none)) (ι u) ↔
    ∃ r,A5 ≤ r ∧ r < M.qs (M.src qe) ∧ u.1=M.dst ((M.σ ^ r) qe)) ∧
   (∀ u v:{ u:M.Vert // u≠z },M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u.1 v.1):=by
 let z:=M.src qe
 let k:=M.qs (M.src qe)
 change A5 < k at bE
 let d : ℕ → D:=fun r=>(M.σ ^ r) qe
 let w : ℕ → M.Vert:=fun r=>M.dst (d r)
 let qq:=d A5
 let M' := M.S1 qe qq
 have L4:qe≠qq:=fun h=>by
  change (M.σ ^ 0) qe=(M.σ ^ A5) qe at h
  have:=(M.ql qe (by omega) bE).mp h;omega
 have K1 : ∀ r,M.src (d r)=z:=fun r=>M.q4 r qe
 have zw : ∀ r,w r≠z:=fun r h=>zl.1 (d r) ((K1 r).trans h.symm)
 let x' := M'.src none
 let y' := M'.src (some none)
 have hR:M'.σ none=some (some (d 0)):=by
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) none)=some (some qe)
  simp[qc,L4]
 have F6:M'.σ (some none)=some (some (d A5)):=by
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) (some none))=some (some qq)
  simp[qc]
 have r7 : ∀ x:D,M'.σ (some (some x)) =
   if M.σ x=qe then some none else if M.σ x=qq then none else some (some (M.σ x)):=by
  intro x
  change (qc (qc M.σ qe) (some qq))
   (Equiv.swap none (some none) (some (some x))) = _
  have wq:Equiv.swap (none:Option (Option D)) (some none) (some (some x))=some (some x) :=
   m7 (by simp) (by simp)
  rw[wq];dsimp only[qc]
  by_cases h1:M.σ x=qe
  · simp[h1]
  · by_cases h2:M.σ x=qq <;> simp[h1,h2,L4.symm]
 have eQ : ∀ r < A5,(M'.σ ^ (r+1)) none=some (some (d r)):=by
  intro r;induction r with
  | zero=>intro _;simpa using hR
  | succ r ih =>
   intro hr
   rw[pow_succ',m9,ih (by omega),r7]
   have h1:M.σ (d r)=d (r+1):=by simp[d,pow_succ',m9]
   have Wt:d (r+1)≠qe:=fun h=>by
    change (M.σ ^ (r+1)) qe=(M.σ ^ 0) qe at h
    have:=(M.ql qe (by omega) (by omega)).mp h;omega
   have Ww:d (r+1)≠qq:=fun h=>by
    have:=(M.ql qe (by omega) bE).mp h;omega
   simp[h1,Wt,Ww]
 have Lh:(M'.σ ^ (A5+1)) none=none:=by
  rw[show A5+1=(A5 - 1)+1+1 by omega,pow_succ',m9,
   eQ (A5 - 1) (by omega),r7]
  have h1:M.σ (d (A5 - 1))=qq:=by
   change M.σ ((M.σ ^ (A5 - 1)) qe)=(M.σ ^ A5) qe
   rw[← m9,← pow_succ',show A5 - 1+1=A5 by omega]
  simp[h1,L4.symm]
 have L1 : ∀ o:Option (Option D),
   M'.src o=x' ↔ o=none ∨ ∃ r < A5,o=some (some (d r)):=by
  intro o
  constructor
  ·
   intro ho
   have hs:M'.σ.SameCycle none o:=((qa M'.σ o none).mp ho).symm
   obtain⟨j,hj,Yh⟩:=gZ M'.σ (by omega) Lh hs
   cases j with
   | zero=>exact Or.inl Yh.symm
   | succ r=>exact Or.inr ⟨r,by omega,(eQ r (by omega)).symm.trans Yh |>.symm⟩
  ·
   rintro (rfl | ⟨r,hr,rfl⟩)
   · rfl
   ·
    exact (qa M'.σ _ none).mpr
     (Equiv.Perm.SameCycle.symm ⟨(r+1 : ℕ),eQ r hr⟩)
 have lF : ∀ j < k - A5,(M'.σ ^ (j+1)) (some none)=some (some (d (A5+j))):=by
  intro j;induction j with
  | zero=>intro _;simpa using F6
  | succ j ih =>
   intro hj
   rw[pow_succ',m9,ih (by omega),r7]
   have h1:M.σ (d (A5+j))=d (A5+j+1):=by simp[d,pow_succ',m9]
   have Wt:d (A5+j+1)≠qe:=fun h=>by
    change (M.σ ^ (A5+j+1)) qe=(M.σ ^ 0) qe at h
    have:=(M.ql qe (by omega) (by omega)).mp h;omega
   have Ww:d (A5+j+1)≠qq:=fun h=>by
    have:=(M.ql qe (by omega) bE).mp h;omega
   rw[show A5+(j+1)=A5+j+1 by omega]
   simp[h1,Wt,Ww]
 have Kf:(M'.σ ^ (k - A5+1)) (some none)=some none:=by
  rw[show k - A5+1=(k - 1 - A5)+1+1 by omega,pow_succ',m9,
   lF (k - 1 - A5) (by omega),show A5+(k - 1 - A5)=k - 1 by omega,r7]
  have h1:M.σ (d (k - 1))=qe:=by
   change M.σ ((M.σ ^ (k - 1)) qe)=qe
   rw[← m9,← pow_succ',show k - 1+1=k by omega]
   exact (M.qt qe).1
  simp[h1]
 have M1 : ∀ o:Option (Option D),
   M'.src o=y' ↔ o=some none ∨ ∃ r,A5 ≤ r ∧ r < k ∧ o=some (some (d r)):=by
  intro o
  constructor
  ·
   intro ho
   have hs:M'.σ.SameCycle (some none) o:=((qa M'.σ o (some none)).mp ho).symm
   obtain⟨j,hj,Yh⟩:=gZ M'.σ (by omega) Kf hs
   cases j with
   | zero=>exact Or.inl Yh.symm
   | succ s =>
    exact Or.inr ⟨A5+s,by omega,by omega,
     ((lF s (by omega)).symm.trans Yh).symm⟩
  ·
   rintro (rfl | ⟨r,hmr,Xo,rfl⟩)
   · rfl
   ·
    let t : ℕ := r - A5+1
    exact (qa M'.σ _ (some none)).mpr (Equiv.Perm.SameCycle.symm
     ⟨(t : ℤ),by
      rw[zpow_natCast]
      simpa[t,show A5+(r - A5)=r by omega] using lF (r - A5) (by omega)⟩)
 have T5:x' ≠ y' := fun h=>by
  rcases (L1 (some none)).mp h.symm with h1 | ⟨_,_,h2⟩
  · simp at h1
  · simp at h2
 have pF : ∀ (n : ℕ) (x:D),M.src x≠z →
   (M'.σ ^ n) (some (some x))=some (some ((M.σ ^ n) x)):=by
  intro n;induction n with
  | zero=>intro _ _;rfl
  | succ n ih =>
   intro x hx
   rw[pow_succ',m9,ih x hx,r7]
   have f7:M.src (M.σ ((M.σ ^ n) x))=M.src x :=
    (M.src_σ _).trans ((M.q4 n x).trans rfl)
   have Wt:M.σ ((M.σ ^ n) x)≠qe:=fun h=>hx (f7.symm.trans (h ▸ rfl))
   have Ww:M.σ ((M.σ ^ n) x)≠qq:=fun h=>hx (f7.symm.trans (h ▸ K1 A5))
   simp[Wt,Ww,pow_succ',m9]
 have tS : ∀ a b:D,M.src a≠z →
   (M'.src (some (some a))=M'.src (some (some b)) ↔ M.src a=M.src b):=by
  intro a b ha
  dsimp only[DartMap.src]
  rw[qa,qa,qb,qb]
  constructor
  ·
   rintro⟨n,hn⟩
   rw[pF n a ha] at hn
   exact⟨n,Option.some.inj (Option.some.inj hn)⟩
  ·
   rintro⟨n,hn⟩
   exact⟨n,by rw[pF n a ha,hn]⟩
 let ι : { u:M.Vert // u≠z } → M'.Vert:=fun u=>M'.src (some (some (Quot.out u.1)))
 have E8 : ∀ (x:D) (hx:M.src x≠z),M'.src (some (some x)) = ι ⟨M.src x,hx⟩:=by
  intro x hx
  dsimp[ι]
  have yd:M.src (Quot.out (M.src x))=M.src x:=Quot.out_eq (M.src x)
  exact (tS x _ hx).mpr yd.symm
 have Q3:Function.Injective ι := by
  intro u v h
  have p0:M.src (Quot.out u.1)=u.1:=Quot.out_eq u.1
  have Hq:M.src (Quot.out v.1)=v.1:=Quot.out_eq v.1
  have Wq:=(tS (Quot.out u.1) (Quot.out v.1) (p0.symm ▸ u.2)).mp h
  exact Subtype.ext (p0.symm.trans (Wq.trans Hq))
 have D2 : ∀ u:{ u:M.Vert // u≠z },ι u≠x' ∧ ι u≠y' := by
  intro u
  have p0:M.src (Quot.out u.1)=u.1:=Quot.out_eq u.1
  constructor
  ·
   intro h
   rcases (L1 (some (some (Quot.out u.1)))).mp h with h1 | ⟨r,_,h2⟩
   · simp at h1
   · exact u.2 (p0.symm.trans ((Option.some.inj (Option.some.inj h2)) ▸ K1 r))
  ·
   intro h
   rcases (M1 (some (some (Quot.out u.1)))).mp h with h1 | ⟨r,_,_,h2⟩
   · simp at h1
   · exact u.2 (p0.symm.trans ((Option.some.inj (Option.some.inj h2)) ▸ K1 r))
 have X1 : ∀ x:D,M.src x=z → ∃ r < k,x=d r:=by
  intro x hx
  have hs:M.σ.SameCycle qe x:=((qa M.σ x qe).mp hx).symm
  obtain⟨r,hr,hreq⟩:=gZ M.σ (M.z8 _)
   (M.qt qe).1 hs
  exact⟨r,hr,hreq.symm⟩
 have d4 : ∀ v:M'.Vert,v=x' ∨ v=y' ∨ ∃ u,v = ι u:=by
  intro v
  induction v using Quotient.ind with
  | _ o =>
   rcases o with _ | (_ | x)
   · exact Or.inl rfl
   · exact Or.inr (Or.inl rfl)
   ·
    by_cases hx:M.src x=z
    ·
     obtain⟨r,Xo,rfl⟩:=X1 x hx
     by_cases Yd:r < A5
     · exact Or.inl ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩))
     · exact Or.inr (Or.inl ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
    · exact Or.inr (Or.inr ⟨⟨M.src x,hx⟩,E8 x hx⟩)
 have G0 : ∀ x:D,M'.dst (some (some x))=M'.src (some (some (M.α x))):=fun _ => rfl
 have b6:M'.graph.Adj x' y' := ⟨T5,none,rfl,rfl⟩
 have r5 : ∀ u:{ u:M.Vert // u≠z },
   M'.graph.Adj x' (ι u) ↔ ∃ r < A5,u.1=w r:=by
  intro u
  constructor
  ·
   rintro⟨_,o,hos,hod⟩
   rcases (L1 o).mp hos with rfl | ⟨r,hr,rfl⟩
   · exact ((D2 u).2 hod.symm).elim
   ·
    rw[G0,E8 (M.α (d r)) (zw r)] at hod
    exact⟨r,hr,(congrArg Subtype.val (Q3 hod)).symm⟩
  ·
   rintro⟨r,hr,huw⟩
   refine⟨(D2 u).1.symm,some (some (d r)),(L1 _).mpr (Or.inr ⟨r,hr,rfl⟩),?_⟩
   rw[G0,E8 (M.α (d r)) (zw r)]
   exact congrArg ι (Subtype.ext huw.symm)
 have hD : ∀ u:{ u:M.Vert // u≠z },
   M'.graph.Adj y' (ι u) ↔ ∃ r,A5 ≤ r ∧ r < k ∧ u.1=w r:=by
  intro u
  constructor
  ·
   rintro⟨_,o,hos,hod⟩
   rcases (M1 o).mp hos with rfl | ⟨r,hmr,Xo,rfl⟩
   · exact ((D2 u).1 hod.symm).elim
   ·
    rw[G0,E8 (M.α (d r)) (zw r)] at hod
    exact⟨r,hmr,Xo,(congrArg Subtype.val (Q3 hod)).symm⟩
  ·
   rintro⟨r,hmr,Xo,huw⟩
   refine⟨(D2 u).2.symm,some (some (d r)),
    (M1 _).mpr (Or.inr ⟨r,hmr,Xo,rfl⟩),?_⟩
   rw[G0,E8 (M.α (d r)) (zw r)]
   exact congrArg ι (Subtype.ext huw.symm)
 have cD : ∀ u v:{ u:M.Vert // u≠z },
   M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u.1 v.1:=by
  intro u v
  constructor
  ·
   rintro⟨Ws,o,hos,hod⟩
   rcases o with _ | (_ | x)
   · exact ((D2 u).1 hos.symm).elim
   · exact ((D2 u).2 hos.symm).elim
   ·
    have Zo:M.src x≠z:=fun h=>by
     obtain⟨r,Xo,rfl⟩:=X1 x h
     by_cases Yd:r < A5
     · exact (D2 u).1 (hos.symm.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩)))
     · exact (D2 u).2 (hos.symm.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
    have Yf:M.dst x≠z:=fun h=>by
     obtain⟨r,Xo,P0⟩:=X1 (M.α x) h
     rw[G0,P0] at hod
     by_cases Yd:r < A5
     · exact (D2 v).1 (hod.symm.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩)))
     · exact (D2 v).2 (hod.symm.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
    have pg:M.src x=u.1:=congrArg Subtype.val (Q3 ((E8 x Zo).symm.trans hos))
    have nv:M.dst x=v.1:=congrArg Subtype.val (Q3 ((E8 (M.α x) Yf).symm.trans hod))
    exact⟨fun h=>Ws (congrArg ι (Subtype.ext h)),x,pg,nv⟩
  ·
   rintro⟨Ws,x,Zo,Yf⟩
   refine⟨fun h=>Ws (congrArg Subtype.val (Q3 h)),some (some x),?_,?_⟩
   · rw[E8 x (fun h=>u.2 (Zo.symm.trans h))];exact congrArg ι (Subtype.ext Zo)
   · rw[G0,E8 (M.α x) (fun h=>v.2 (Yf.symm.trans h))];exact congrArg ι (Subtype.ext Yf)
 have P1:M'.zf:=by
  constructor
  ·
   intro o Wq
   rcases o with _ | (_ | x)
   · exact T5 Wq
   · exact T5 Wq.symm
   ·
    by_cases Zo:M.src x=z
    ·
     have Yf:M.dst x≠z:=fun h=>zl.1 x (Zo.trans h.symm)
     rw[G0,E8 (M.α x) Yf] at Wq
     obtain⟨r,Xo,rfl⟩:=X1 x Zo
     by_cases Yd:r < A5
     · exact (D2 _).1 (Wq.symm.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩)))
     · exact (D2 _).2 (Wq.symm.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
    ·
     rw[E8 x Zo] at Wq
     by_cases Yf:M.dst x=z
     ·
      obtain⟨r,Xo,P0⟩:=X1 (M.α x) Yf
      rw[G0,P0] at Wq
      by_cases Yd:r < A5
      · exact (D2 _).1 (Wq.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩)))
      · exact (D2 _).2 (Wq.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
     ·
      rw[G0,E8 (M.α x) Yf] at Wq
      exact zl.1 x (congrArg Subtype.val (Q3 Wq))
  ·
   intro R2 X4 hs hd
   by_cases hsx:M'.src R2=x'
   ·
    rcases (L1 R2).mp hsx with rfl | ⟨W9,Ys,rfl⟩ <;>
    rcases (L1 X4).mp (hs.symm.trans hsx) with rfl | ⟨V9,yc,rfl⟩
    · rfl
    ·
     rw[G0,E8 (M.α (d V9)) (zw V9)] at hd
     exact ((D2 _).2 hd.symm).elim
    ·
     rw[G0,E8 (M.α (d W9)) (zw W9)] at hd
     exact ((D2 _).2 hd).elim
    ·
     rw[G0,G0,E8 _ (zw W9),E8 _ (zw V9)] at hd
     have T2:w W9=w V9:=congrArg Subtype.val (Q3 hd)
     have P0:=A6.z2 M zl qe (by omega) (by omega) T2
     rw[P0]
   ·
    by_cases hsy:M'.src R2=y'
    ·
     rcases (M1 R2).mp hsy with rfl | ⟨W9,xr,Ys,rfl⟩ <;>
     rcases (M1 X4).mp (hs.symm.trans hsy) with rfl | ⟨V9,hm2,yc,rfl⟩
     · rfl
     ·
      rw[G0,E8 (M.α (d V9)) (zw V9)] at hd
      exact ((D2 _).1 hd.symm).elim
     ·
      rw[G0,E8 (M.α (d W9)) (zw W9)] at hd
      exact ((D2 _).1 hd).elim
     ·
      rw[G0,G0,E8 _ (zw W9),E8 _ (zw V9)] at hd
      have T2:w W9=w V9:=congrArg Subtype.val (Q3 hd)
      have P0:=A6.z2 M zl qe Ys yc T2
      rw[P0]
    ·
     rcases d4 (M'.src R2) with h1 | h2 | ⟨u,hu⟩
     · exact (hsx h1).elim
     · exact (hsy h2).elim
     ·
      have Rd : ∃ N4:D,R2=some (some N4) ∧ M.src N4=u.1:=by
       rcases R2 with _ | (_ | N4)
       · exact (hsx rfl).elim
       · exact (hsy rfl).elim
       ·
        have mA:M.src N4≠z:=fun h=>by
         obtain⟨r,Xo,rfl⟩:=X1 N4 h
         by_cases Yd:r < A5
         · exact hsx ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩))
         · exact hsy ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩))
        exact⟨N4,rfl,congrArg Subtype.val (Q3 ((E8 N4 mA).symm.trans hu))⟩
      have Dv : ∃ M6:D,X4=some (some M6) ∧ M.src M6=u.1:=by
       rcases X4 with _ | (_ | M6)
       · exact ((D2 u).1 (hu.symm.trans hs)).elim
       · exact ((D2 u).2 (hu.symm.trans hs)).elim
       ·
        have mA:M.src M6≠z:=fun h=>by
         obtain⟨r,Xo,rfl⟩:=X1 M6 h
         by_cases Yd:r < A5
         · exact (D2 u).1 (hu.symm.trans (hs.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩))))
         · exact (D2 u).2 (hu.symm.trans (hs.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩))))
        exact⟨M6,rfl,congrArg Subtype.val (Q3 ((E8 M6 mA).symm.trans (hs.symm.trans hu)))⟩
      obtain⟨N4,rfl,Zl⟩:=Rd
      obtain⟨M6,rfl,Zz⟩:=Dv
      have kS:M.dst N4=M.dst M6:=by
       by_cases hdz1:M.dst N4=z
       ·
        by_cases hdz2:M.dst M6=z
        · exact hdz1.trans hdz2.symm
        ·
         exfalso
         rw[G0,G0,E8 (M.α M6) hdz2] at hd
         obtain⟨r,Xo,P0⟩:=X1 (M.α N4) hdz1
         rw[P0] at hd
         by_cases Yd:r < A5
         · exact (D2 _).1 (hd.symm.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩)))
         · exact (D2 _).2 (hd.symm.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
       ·
        by_cases hdz2:M.dst M6=z
        ·
         exfalso
         rw[G0,G0,E8 (M.α N4) hdz1] at hd
         obtain⟨r,Xo,P0⟩:=X1 (M.α M6) hdz2
         rw[P0] at hd
         by_cases Yd:r < A5
         · exact (D2 _).1 (hd.trans ((L1 _).mpr (Or.inr ⟨r,Yd,rfl⟩)))
         · exact (D2 _).2 (hd.trans ((M1 _).mpr (Or.inr ⟨r,by omega,Xo,rfl⟩)))
        ·
         rw[G0,G0,E8 _ hdz1,E8 _ hdz2] at hd
         exact congrArg Subtype.val (Q3 hd)
      rw[zl.2 N4 M6 (Zl.trans Zz.symm) kS]
 let wd:M.Vert → M'.Vert:=fun a=>if ha:a=z then x' else ι ⟨a,ha⟩
 have Pn : ∀ {a b:M.Vert},M.graph.Adj a b → M'.graph.Reachable (wd a) (wd b):=by
  intro a b Wu
  by_cases haz:a=z
  ·
   subst haz
   have wp:b≠z:=Wu.ne.symm
   dsimp only[wd];rw[dif_pos rfl,dif_neg wp]
   obtain⟨r,Xo,hbr⟩:=(A6.aZ M zl qe b).mp Wu
   by_cases Yd:r < A5
   · exact ((r5 ⟨b,wp⟩).mpr ⟨r,Yd,hbr⟩).reachable
   ·
    exact b6.reachable.trans
     (((hD ⟨b,wp⟩).mpr ⟨r,by omega,Xo,hbr⟩).reachable)
  ·
   by_cases wp:b=z
   ·
    subst wp
    dsimp only[wd];rw[dif_neg haz,dif_pos rfl]
    obtain⟨r,Xo,har⟩:=(A6.aZ M zl qe a).mp Wu.symm
    by_cases Yd:r < A5
    · exact ((r5 ⟨a,haz⟩).mpr ⟨r,Yd,har⟩).symm.reachable
    ·
     exact (((hD ⟨a,haz⟩).mpr ⟨r,by omega,Xo,har⟩).symm.reachable).trans
      b6.symm.reachable
   ·
    dsimp only[wd];rw[dif_neg haz,dif_neg wp]
    exact ((cD ⟨a,haz⟩ ⟨b,wp⟩).mpr Wu).reachable
 have yW : ∀ {a b:M.Vert},M.graph.Walk a b → M'.graph.Reachable (wd a) (wd b):=by
  intro a b wk;induction wk with
  | nil=>exact SimpleGraph.Reachable.refl _
  | cons h _ ih=>exact (Pn h).trans ih
 have J2:M'.z4:=by
  refine⟨⟨none⟩,?_⟩
  have:Nonempty M'.Vert:=⟨x'⟩
  have uk : ∀ v:M'.Vert,M'.graph.Reachable x' v:=by
   intro v
   rcases d4 v with rfl | rfl | ⟨u,rfl⟩
   · exact SimpleGraph.Reachable.refl _
   · exact b6.reachable
   ·
    obtain⟨wk⟩:=Xb.1.2.preconnected z u.1
    have hr:=yW wk
    dsimp only[wd] at hr
    rw[dif_pos rfl,dif_neg u.2] at hr
    exact hr
  exact⟨fun a b=>(uk a).symm.trans (uk b)⟩
 have aS:M'.V=M.V+1:=M.Hu qe qq L4 (K1 A5).symm
 have uX:M'.F=M.F:=M.Fy qe qq L4
 have Vp:M'.E=M.E+1:=M.Gw qe qq
 have Xm : M'.qj:=⟨J2,by have:=Xb.2;omega⟩
 exact⟨Xm,P1,aS,ι,Q3,T5,D2,d4,E8,
  b6,r5,hD,cD⟩
lemma qN {D:Type} [Fintype D] (N:DartMap D)
  (Xb:N.qj) (zl:N.zf) (Ym:3 ≤ N.V)
  (p q:D) (hφ2:N.φ (N.φ p)=q)
  (N2:N.src p≠N.src q) (a0 : ¬ N.graph.Adj (N.src p) (N.src q)) :
  (N.qg p q).qj ∧
  (N.qg p q).zf ∧
  (N.qg p q).V=N.V ∧
  ∃ (ιV:N.Vert ≃ (N.qg p q).Vert),
   (∀ x:D,ιV (N.src x)=(N.qg p q).src (some (some x))) ∧
   (∀ u v:N.Vert,(N.qg p q).graph.Adj (ιV u) (ιV v) ↔
    N.graph.Adj u v ∨ (u=N.src p ∧ v=N.src q) ∨ (u=N.src q ∧ v=N.src p)) ∧
   (∀ a b c:D,N.φ a=b → N.φ b=c → b≠p → b≠q → c≠p → c≠q →
    (N.qg p q).φ ((N.qg p q).φ (some (some a)))=some (some c)):=by
 have gD:(N.φ ^ 2) p=q:=by simpa[pow_two,m9] using hφ2
 have ng:3 ≤ N.qr (N.face p):=N.v9 Xb.1 zl Ym (N.face p)
 have nC:p≠q:=fun h=>by
  have Wq:(N.φ ^ 0) p=(N.φ ^ 2) p:=by simpa[gD] using h
  have:=(N.w5 p (by omega) (by omega)).mp Wq
  omega
 have dF:N.face p=N.face q:=by rw[← gD];exact (N.vA 2 p).symm
 obtain⟨Xm,P1,ιV,T6,_,_,fF,_,_,_,_,_⟩ :=
  N.z0 p q Xb zl dF nC N2 a0 (by omega) (by omega) gD
 obtain⟨_,_,_,_,_,_,_,nW,_⟩ :=
  N.cP p q Xb nC dF
 refine⟨Xm,P1,N.X5 p q,ιV,T6,fF,?_⟩
 intro a b c Wu hbc hbp hbq hcp hcq
 have h1:(N.qg p q).φ (some (some a))=some (some b):=by
  rw[nW a];simp[Wu,hbp,hbq]
 have h2:(N.qg p q).φ (some (some b))=some (some c):=by
  rw[nW b];simp[hbc,hcp,hcq]
 rw[h1,h2]
end
end A1.DartMap
namespace A6
noncomputable section
open scoped Classical
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n A1 A1.PermCycles A1.DartMap
private lemma vS (P : ℕ → Prop) (h0:P 0) :
  ∀ T : ℕ,¬ P T → ∃ t : ℕ,P t ∧ ¬ P (t+1)
 | 0,hT=>(hT h0).elim
 | T+1,hT1=>by
  by_cases hT:P T
  · exact⟨T,hT,hT1⟩
  · exact vS P h0 T hT
lemma Hw {d3 g9:Type} [Fintype d3] [Fintype g9]
  {W4:SimpleGraph d3} {jJ:SimpleGraph g9} (Yp:W4 ≃g jJ) (k : ℕ)
  (hk:IsKVertexConnected W4 k):IsKVertexConnected jJ k:=by
 refine⟨by rw[← Fintype.card_congr Yp.toEquiv];exact hk.1,fun X hX => ?_⟩
 let gS:Finset d3:=X.image Yp.symm
 have Kv:gS.card < k:=Finset.card_image_le.trans_lt hX
 have m5:=hk.2 gS Kv
 let Mw:W4.induce ((gS:Set d3)ᶜ) ≃g jJ.induce ((X:Set g9)ᶜ) :=
  {
   toFun:=fun u=>⟨Yp u.1,fun hm=>u.2 (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨Yp u.1,Finset.mem_coe.mp hm,Yp.left_inv u.1⟩))⟩
   invFun:=fun v=>⟨Yp.symm v.1,fun hm=>v.2 (by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨w,hwX,T2⟩
    have xz:w=v.1:=Yp.symm.injective T2
    exact Finset.mem_coe.mpr (xz ▸ hwX))⟩
   left_inv:=fun u=>Subtype.ext (Yp.left_inv u.1)
   right_inv:=fun v=>Subtype.ext (Yp.right_inv v.1)
   map_rel_iff' := by
    intro a b
    exact Yp.map_rel_iff }
 exact Mw.connected_iff.mp m5
lemma lY {V W:Type} {G:SimpleGraph V} {H:SimpleGraph W}
  {x y:V} (hadj:G.Adj x y)
  {vx vy:W} (xl:vx≠vy) (b6:H.Adj vx vy)
  (φ : { u:V // u≠x ∧ u≠y } → W)
  (c8:Function.Injective φ)
  (U5 : ∀ u,φ u≠vx ∧ φ u≠vy)
  (d4 : ∀ w:W,w=vx ∨ w=vy ∨ ∃ u,w = φ u)
  (rA : ∀ u,H.Adj vx (φ u) ↔ G.Adj x u.1)
  (rR : ∀ u,H.Adj vy (φ u) ↔ G.Adj y u.1)
  (cD : ∀ u v,H.Adj (φ u) (φ v) ↔ G.Adj u.1 v.1) :
  ∃ e:V ≃ W,∀ p q:V,G.Adj p q ↔ H.Adj (e p) (e q):=by
 have Wv:x≠y:=hadj.ne
 let f:V → W:=fun p =>
  if ye:p=x then vx else if Yq:p=y then vy else φ ⟨p,ye,Yq⟩
 have Zi:f x=vx:=by simp[f]
 have Zj:f y=vy:=by simp[f,Wv.symm]
 have U9 : ∀ (p:V) (ye:p≠x) (Yq:p≠y),f p = φ ⟨p,ye,Yq⟩ :=
  fun p ye Yq=>by simp[f,ye,Yq]
 have W5:Function.Bijective f:=by
  constructor
  ·
   intro p q hpq
   by_cases ye:p=x
   ·
    subst p;rw[Zi] at hpq
    by_cases Zm:q=x
    · exact Zm.symm
    ·
     by_cases Zg:q=y
     · subst q;rw[Zj] at hpq;exact (xl hpq).elim
     · rw[U9 q Zm Zg] at hpq;exact ((U5 _).1 hpq.symm).elim
   ·
    by_cases Yq:p=y
    ·
     subst p;rw[Zj] at hpq
     by_cases Zm:q=x
     · subst q;rw[Zi] at hpq;exact (xl hpq.symm).elim
     ·
      by_cases Zg:q=y
      · exact Zg.symm
      · rw[U9 q Zm Zg] at hpq;exact ((U5 _).2 hpq.symm).elim
    ·
     rw[U9 p ye Yq] at hpq
     by_cases Zm:q=x
     · subst q;rw[Zi] at hpq;exact ((U5 _).1 hpq).elim
     ·
      by_cases Zg:q=y
      · subst q;rw[Zj] at hpq;exact ((U5 _).2 hpq).elim
      ·
       rw[U9 q Zm Zg] at hpq
       exact congrArg Subtype.val (c8 hpq)
  ·
   intro w
   rcases d4 w with rfl | rfl | ⟨u,rfl⟩
   · exact⟨x,Zi⟩
   · exact⟨y,Zj⟩
   · exact⟨u.1,U9 u.1 u.2.1 u.2.2⟩
 refine⟨Equiv.ofBijective f W5,fun p q => ?_⟩
 change G.Adj p q ↔ H.Adj (f p) (f q)
 by_cases ye:p=x
 ·
  subst p;rw[Zi]
  by_cases Zm:q=x
  ·
   subst q;rw[Zi]
   exact⟨fun h=>(G.loopless.irrefl _ h).elim,fun h=>(H.loopless.irrefl _ h).elim⟩
  ·
   by_cases Zg:q=y
   · subst q;rw[Zj];exact⟨fun _ => b6,fun _ => hadj⟩
   · rw[U9 q Zm Zg,rA]
 ·
  by_cases Yq:p=y
  ·
   subst p;rw[Zj]
   by_cases Zm:q=x
   · subst q;rw[Zi];exact⟨fun _ => b6.symm,fun _ => hadj.symm⟩
   ·
    by_cases Zg:q=y
    ·
     subst q;rw[Zj]
     exact⟨fun h=>(G.loopless.irrefl _ h).elim,fun h=>(H.loopless.irrefl _ h).elim⟩
    · rw[U9 q Zm Zg,rR]
  ·
   rw[U9 p ye Yq]
   by_cases Zm:q=x
   · subst q;rw[Zi,H.adj_comm,rA,G.adj_comm]
   ·
    by_cases Zg:q=y
    · subst q;rw[Zj,H.adj_comm,rR,G.adj_comm]
    · rw[U9 q Zm Zg,cD]
private def A2 {V D:Type} [Fintype D] (M:DartMap D) {y:V}
  (e:{ u:V // u≠y } ≃ M.Vert) (qe:D) (r:Fin (M.qs (M.src qe))):V :=
 (e.symm (M.dst ((M.σ ^ r.1) qe))).1
private def F3 {V D:Type} [Fintype D] (G:SimpleGraph V) (M:DartMap D) {y:V}
  (e:{ u:V // u≠y } ≃ M.Vert) (qe:D) (v:V):Finset (Fin (M.qs (M.src qe))) :=
 Finset.univ.filter (fun r=>G.Adj v (A2 M e qe r))
private lemma g5 {V:Type} (G:SimpleGraph V) {x y:V} (hadj:G.Adj x y)
  (a b:V) (yo:a≠x) (hay:a≠y) (wc:b≠x) (hby:b≠y) :
  (W3 G x y hadj).Adj ⟨a,hay⟩ ⟨b,hby⟩ ↔ G.Adj a b:=by
 let π := zd x y hadj.ne
 have hp : ∀ (u c:V) (hcx:c≠x) (hcy:c≠y),π u=⟨c,hcy⟩ ↔ u=c:=by
  intro u c hcx hcy;dsimp[π,zd]
  by_cases huy:u=y
  · subst u;rw[dif_pos rfl];simp[Subtype.ext_iff,hcx.symm,hcy.symm]
  · rw[dif_neg huy];simp[Subtype.ext_iff]
 constructor
 ·
  rintro⟨_,u',w',hu',hw',huw⟩
  rwa[(hp u' a yo hay).mp hu',(hp w' b wc hby).mp hw'] at huw
 ·
  intro Wu
  exact⟨fun h=>Wu.ne (congrArg Subtype.val h),
   a,b,(hp a a yo hay).mpr rfl,(hp b b wc hby).mpr rfl,Wu⟩
private lemma kF {V:Type} (G:SimpleGraph V) {x y:V} (hadj:G.Adj x y)
  (b:V) (wc:b≠x) (hby:b≠y) :
  (W3 G x y hadj).Adj ⟨x,hadj.ne⟩ ⟨b,hby⟩ ↔ (G.Adj x b ∨ G.Adj y b):=by
 let π := zd x y hadj.ne
 have wi : ∀ u:V,π u=⟨x,hadj.ne⟩ ↔ u=x ∨ u=y:=by
  intro u;dsimp[π,zd]
  by_cases huy:u=y
  · subst u;simp[hadj.ne.symm]
  · rw[dif_neg huy];simp[Subtype.ext_iff,huy]
 have hp : ∀ u:V,π u=⟨b,hby⟩ ↔ u=b:=by
  intro u;dsimp[π,zd]
  by_cases huy:u=y
  · subst u;rw[dif_pos rfl];simp[Subtype.ext_iff,wc.symm,hby.symm]
  · rw[dif_neg huy];simp[Subtype.ext_iff]
 constructor
 ·
  rintro⟨_,u',w',hu',hw',huw⟩
  rw[(hp w').mp hw'] at huw
  rcases (wi u').mp hu' with rfl | rfl
  · exact Or.inl huw
  · exact Or.inr huw
 ·
  rintro (Xv | kt)
  ·
   exact⟨fun h=>wc (congrArg Subtype.val h).symm,
    x,b,(wi x).mpr (Or.inl rfl),(hp b).mpr rfl,Xv⟩
  ·
   exact⟨fun h=>wc (congrArg Subtype.val h).symm,
    y,b,(wi y).mpr (Or.inr rfl),(hp b).mpr rfl,kt⟩
private lemma tT {V:Type} [Fintype V] {G:SimpleGraph V}
  (h3conn:IsKVertexConnected G 3) (hwf:zz G)
  {x y:V} (hadj:G.Adj x y)
  {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (Zp:4 ≤ M.V)
  (d0:IsKVertexConnected M.graph 3)
  (e:{ u:V // u≠y } ≃ M.Vert)
  (he : ∀ a b,(W3 G x y hadj).Adj a b ↔ M.graph.Adj (e a) (e b))
  (qe:D) (M4:M.src qe=e ⟨x,hadj.ne⟩) :
  3 ≤ M.qs (M.src qe) ∧
  Function.Injective (A2 M e qe) ∧
  (∀ r,A2 M e qe r≠x ∧ A2 M e qe r≠y) ∧
  (∀ u:V,u≠x → u≠y →
   ((G.Adj x u ∨ G.Adj y u) ↔ ∃ r,u=A2 M e qe r)) ∧
  F3 G M e qe x∪F3 G M e qe y=Finset.univ ∧
  2 ≤ (F3 G M e qe x).card ∧
  2 ≤ (F3 G M e qe y).card ∧
  (F3 G M e qe x∩F3 G M e qe y).card ≤ 2 ∧
  (¬ ∃ D0 B8 B7 B4:Fin (M.qs (M.src qe)),
   D0.1 < B8.1 ∧ B8.1 < B7.1 ∧ B7.1 < B4.1 ∧
   D0 ∈ F3 G M e qe x ∧ B8 ∈ F3 G M e qe y ∧
   B7 ∈ F3 G M e qe x ∧ B4 ∈ F3 G M e qe y) ∧
  (¬ ∃ D0 B8 B7 B4:Fin (M.qs (M.src qe)),
   D0.1 < B8.1 ∧ B8.1 < B7.1 ∧ B7.1 < B4.1 ∧
   D0 ∈ F3 G M e qe y ∧ B8 ∈ F3 G M e qe x ∧
   B7 ∈ F3 G M e qe y ∧ B4 ∈ F3 G M e qe x):=by
 let xg:{ u:V // u≠y }:=⟨x,hadj.ne⟩
 let k:=M.qs (M.src qe)
 have ya:3 ≤ k:=mK M zl d0 (M.src qe)
 let w : ℕ → M.Vert:=fun r=>M.dst ((M.σ ^ r) qe)
 have zw : ∀ r,w r≠M.src qe:=fun r h =>
  zl.1 ((M.σ ^ r) qe) ((M.q4 r qe).trans h.symm)
 have h9 : ∀ r:Fin k,A2 M e qe r≠x ∧ A2 M e qe r≠y:=by
  intro r
  refine⟨fun hx => ?_,(e.symm (w r.1)).2⟩
  have Wr:e.symm (w r.1)=xg:=Subtype.ext hx
  exact zw r.1 ((e.apply_symm_apply (w r.1)).symm.trans ((congrArg e Wr).trans M4.symm))
 have mX:Function.Injective (A2 M e qe):=by
  intro r s hrs
  have Wr:e.symm (w r.1)=e.symm (w s.1):=Subtype.ext hrs
  have T2:w r.1=w s.1:=e.symm.injective Wr
  exact Fin.ext (z2 M zl qe r.2 s.2 T2)
 have b7 : ∀ (u:V),u≠x → u≠y →
   ((G.Adj x u ∨ G.Adj y u) ↔ ∃ r,u=A2 M e qe r):=by
  intro u Yy huy
  rw[← kF G hadj u Yy huy,he xg ⟨u,huy⟩,← M4,
   aZ M zl qe]
  constructor
  ·
   rintro⟨r,Xo,heu⟩
   refine⟨⟨r,Xo⟩,?_⟩
   dsimp[A2]
   rw[← heu,e.symm_apply_apply]
  ·
   rintro⟨r,rfl⟩
   refine⟨r.1,r.2,?_⟩
   dsimp[A2]
   have Wr:(⟨(e.symm (w r.1)).1,huy⟩:{ u:V // u≠y })=e.symm (w r.1) :=
    Subtype.ext rfl
   rw[Wr,e.apply_symm_apply]
 let A:=F3 G M e qe x
 let B:=F3 G M e qe y
 have t3:A∪B=Finset.univ:=by
  ext r
  simp only[Finset.mem_union,Finset.mem_univ,iff_true,A,B,F3,Finset.mem_filter,true_and]
  exact (b7 (A2 M e qe r) (h9 r).1 (h9 r).2).mpr ⟨r,rfl⟩
 have zL:2 ≤ A.card:=by
  have kl:=hW G 3 h3conn x
  have Wr:Finset.univ.filter (G.Adj x) ⊆ insert y (A.image (A2 M e qe)):=by
   intro u hu
   have Yb:G.Adj x u:=(Finset.mem_filter.mp hu).2
   by_cases huy:u=y
   · subst u;exact Finset.mem_insert_self y _
   ·
    obtain⟨r,rfl⟩:=(b7 u Yb.ne.symm huy).mp (Or.inl Yb)
    exact Finset.mem_insert_of_mem
     (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,Yb⟩,rfl⟩)
  have yn:=Finset.card_le_card Wr
  have Zf:=Finset.card_insert_le y (A.image (A2 M e qe))
  have xk:(A.image (A2 M e qe)).card ≤ A.card:=Finset.card_image_le
  omega
 have Ks:2 ≤ B.card:=by
  have kl:=hW G 3 h3conn y
  have Wr:Finset.univ.filter (G.Adj y) ⊆ insert x (B.image (A2 M e qe)):=by
   intro u hu
   have Zu:G.Adj y u:=(Finset.mem_filter.mp hu).2
   by_cases Yy:u=x
   · subst u;exact Finset.mem_insert_self x _
   ·
    obtain⟨r,rfl⟩:=(b7 u Yy Zu.ne.symm).mp (Or.inr Zu)
    exact Finset.mem_insert_of_mem
     (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,Zu⟩,rfl⟩)
  have yn:=Finset.card_le_card Wr
  have Zf:=Finset.card_insert_le x (B.image (A2 M e qe))
  have xk:(B.image (A2 M e qe)).card ≤ B.card:=Finset.card_image_le
  omega
 obtain⟨IM,Se,Cr,Rh,Av,Sm⟩ :=
  Ma M Xb zl Zp d0 qe
 let IV:Fin k → Set V:=fun r=>{ u:V | ∃ huy:u≠y,e ⟨u,huy⟩ ∈ IM r }
 have Z6 : ∀ r:Fin k,x ∉ IV r ∧ y ∉ IV r:=by
  intro r;constructor
  ·
   rintro⟨hxy',Xk⟩
   have Wr:(⟨x,hxy'⟩:{ u:V // u≠y })=xg:=Subtype.ext rfl
   rw[Wr,← M4] at Xk
   exact Se r Xk
  · rintro⟨hyy,_⟩;exact hyy rfl
 have U7 : ∀ r:Fin k,A2 M e qe r ∈ IV r:=fun r=>by
  refine⟨(h9 r).2,?_⟩
  have Wr:(⟨A2 M e qe r,(h9 r).2⟩:{ u:V // u≠y })=e.symm (w r.1) :=
   Subtype.ext rfl
  rw[Wr,e.apply_symm_apply]
  exact Cr r
 have kM : ∀ r s:Fin k,r≠s → Disjoint (IV r) (IV s):=by
  intro r s hrs
  rw[Set.disjoint_left]
  rintro u ⟨_,hmr⟩ ⟨_,hms⟩
  exact Set.disjoint_left.mp (Rh r s hrs) hmr hms
 have jG : ∀ r:Fin k,(G.induce (IV r)).Connected:=by
  intro r
  let Sk:G.induce (IV r) ≃g M.graph.induce (IM r) :=
   {
    toFun:=fun p=>⟨e ⟨p.1,p.2.choose⟩,p.2.choose_spec⟩
    invFun:=fun q=>⟨(e.symm q.1).1,(e.symm q.1).2,by
     have Wr:(⟨(e.symm q.1).1,(e.symm q.1).2⟩:{ u:V // u≠y })=e.symm q.1 :=
      Subtype.ext rfl
     rw[Wr,e.apply_symm_apply];exact q.2⟩
    left_inv:=fun p=>by
     apply Subtype.ext;dsimp
     exact congrArg Subtype.val (e.symm_apply_apply ⟨p.1,p.2.choose⟩)
    right_inv:=fun q=>by
     apply Subtype.ext;dsimp
     exact e.apply_symm_apply q.1
    map_rel_iff' := by
     intro p q
     change M.graph.Adj (e ⟨p.1,p.2.choose⟩) (e ⟨q.1,q.2.choose⟩) ↔ G.Adj p.1 q.1
     rw[← he]
     have ye:p.1≠x:=fun h=>(Z6 r).1 (h ▸ p.2)
     have Zm:q.1≠x:=fun h=>(Z6 r).1 (h ▸ q.2)
     exact g5 G hadj p.1 q.1 ye p.2.choose Zm q.2.choose }
  exact Sk.symm.connected_iff.mp (Av r)
 have lV : ∀ r:Fin k,
   ∃ u ∈ IV r,∃ v ∈ IV ⟨(r.1+1) % k,Nat.mod_lt _ (by omega)⟩,G.Adj u v:=by
  intro r
  obtain⟨um,hum,vm,hvm,hadjm⟩:=Sm r
  let uH:=e.symm um
  let vH:=e.symm vm
  have ui:uH.1 ∈ IV r:=⟨uH.2,by
   have hs:(⟨uH.1,uH.2⟩:{ u:V // u≠y })=uH:=Subtype.ext rfl
   rw[hs,e.apply_symm_apply];exact hum⟩
  have vu:vH.1 ∈ IV ⟨(r.1+1) % k,Nat.mod_lt _ (by omega)⟩:=⟨vH.2,by
   have hs:(⟨vH.1,vH.2⟩:{ u:V // u≠y })=vH:=Subtype.ext rfl
   rw[hs,e.apply_symm_apply];exact hvm⟩
  have Yy:uH.1≠x:=fun h=>(Z6 r).1 (h ▸ ui)
  have wh:vH.1≠x:=fun h=>(Z6 _).1 (h ▸ vu)
  have yM:(W3 G x y hadj).Adj uH vH:=by
   rw[he];simpa[uH,vH] using hadjm
  exact⟨uH.1,ui,vH.1,vu,
   (g5 G hadj uH.1 vH.1 Yy uH.2 wh vH.2).mp yM⟩
 have xM:(A∩B).card ≤ 2:=by
  by_contra Zb
  have h3:3 ≤ (A∩B).card:=by omega
  have Wt:(A∩B).Nonempty:=Finset.card_pos.mp (by omega)
  let E7:=(A∩B).min' Wt
  let D5:=(A∩B).max' Wt
  have gN:E7 ∈ A∩B:=Finset.min'_mem _ Wt
  have lA:D5 ∈ A∩B:=Finset.max'_mem _ Wt
  have Jl:D5≠E7:=fun Wq=>by
   have Wr:A∩B ⊆ {E7}:=fun u hu=>by
    have h1:E7 ≤ u:=Finset.min'_le _ u hu
    have h2:u ≤ D5:=Finset.le_max' _ u hu
    rw[Wq] at h2
    exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
   have yn:=(Finset.card_le_card Wr).trans (Finset.card_singleton E7).le
   omega
  have Km:D5 ∈ (A∩B).erase E7:=Finset.mem_erase.mpr ⟨Jl,lA⟩
  have Ud:(((A∩B).erase E7).erase D5).card=(A∩B).card - 2:=by
   rw[Finset.card_erase_of_mem Km,Finset.card_erase_of_mem gN]
   omega
  obtain⟨E4,tP⟩:=Finset.card_pos.mp (show 0 < (((A∩B).erase E7).erase D5).card by omega)
  have Ko:E4≠D5:=(Finset.mem_erase.mp tP).1
  have pA:=(Finset.mem_erase.mp tP).2
  have Py:E4≠E7:=(Finset.mem_erase.mp pA).1
  have dA:E4 ∈ A∩B:=(Finset.mem_erase.mp pA).2
  have Xq:E7.1 < E4.1:=lt_of_le_of_ne (Finset.min'_le _ E4 dA)
   (fun h=>Py (Fin.ext h).symm)
  have Yg:E4.1 < D5.1:=lt_of_le_of_ne (Finset.le_max' _ E4 dA)
   (fun h=>Ko (Fin.ext h))
  have k8 : ∀ j ∈ A∩B,(∃ u ∈ IV j,G.Adj x u) ∧ (∃ u ∈ IV j,G.Adj y u):=by
   intro j hj
   obtain⟨hjA,hjB⟩:=Finset.mem_inter.mp hj
   exact⟨⟨A2 M e qe j,U7 j,(Finset.mem_filter.mp hjA).2⟩,
      ⟨A2 M e qe j,U7 j,(Finset.mem_filter.mp hjB).2⟩⟩
  exact hwf.1 (Cw hadj ya IV Z6 kM jG lV
   E7 E4 D5 Xq Yg
   (k8 E7 gN).1 (k8 E7 gN).2
   (k8 E4 dA).1 (k8 E4 dA).2
   (k8 D5 lA).1 (k8 D5 lA).2)
 have Qw : ¬ ∃ D0 B8 B7 B4:Fin k,D0.1 < B8.1 ∧ B8.1 < B7.1 ∧ B7.1 < B4.1 ∧
   D0 ∈ A ∧ B8 ∈ B ∧ B7 ∈ A ∧ B4 ∈ B:=by
  rintro⟨D0,B8,B7,B4,Xq,Yg,h34,h1A,h2B,h3A,h4B⟩
  exact hwf.2 (nL hadj ya IV Z6 kM jG lV
   D0 B8 B7 B4 Xq Yg h34
   ⟨A2 M e qe D0,U7 D0,(Finset.mem_filter.mp h1A).2⟩
   ⟨A2 M e qe B8,U7 B8,(Finset.mem_filter.mp h2B).2⟩
   ⟨A2 M e qe B7,U7 B7,(Finset.mem_filter.mp h3A).2⟩
   ⟨A2 M e qe B4,U7 B4,(Finset.mem_filter.mp h4B).2⟩)
 have Fr : ¬ ∃ D0 B8 B7 B4:Fin k,D0.1 < B8.1 ∧ B8.1 < B7.1 ∧ B7.1 < B4.1 ∧
   D0 ∈ B ∧ B8 ∈ A ∧ B7 ∈ B ∧ B4 ∈ A:=by
  rintro⟨D0,B8,B7,B4,Xq,Yg,h34,h1B,h2A,h3B,h4A⟩
  have xN : ∀ r:Fin k,y ∉ IV r ∧ x ∉ IV r:=fun r=>⟨(Z6 r).2,(Z6 r).1⟩
  exact hwf.2 (nL hadj.symm ya IV xN kM jG lV
   D0 B8 B7 B4 Xq Yg h34
   ⟨A2 M e qe D0,U7 D0,(Finset.mem_filter.mp h1B).2⟩
   ⟨A2 M e qe B8,U7 B8,(Finset.mem_filter.mp h2A).2⟩
   ⟨A2 M e qe B7,U7 B7,(Finset.mem_filter.mp h3B).2⟩
   ⟨A2 M e qe B4,U7 B4,(Finset.mem_filter.mp h4A).2⟩)
 exact⟨ya,mX,h9,b7,t3,zL,Ks,xM,Qw,Fr⟩
private lemma xG {k : ℕ} (ya:3 ≤ k) (S T:Finset (Fin k))
  (hST:S ⊆ T) (v6:S∪T=Finset.univ) (hS2:S.card=2)
  (hno1 : ¬ ∃ D0 B8 B7 B4:Fin k,D0.1 < B8.1 ∧ B8.1 < B7.1 ∧ B7.1 < B4.1 ∧
   D0 ∈ S ∧ B8 ∈ T ∧ B7 ∈ S ∧ B4 ∈ T)
  (hno2 : ¬ ∃ D0 B8 B7 B4:Fin k,D0.1 < B8.1 ∧ B8.1 < B7.1 ∧ B7.1 < B4.1 ∧
   D0 ∈ T ∧ B8 ∈ S ∧ B7 ∈ T ∧ B4 ∈ S) :
  T=Finset.univ ∧
  ∃ a₁ a₂ : Fin k,S={a₁,a₂} ∧
   (a₂.1=a₁.1+1 ∨ (a₁.1=0 ∧ a₂.1=k - 1)):=by
 have dK:T=Finset.univ:=by
  rw[← Finset.union_eq_right.mpr hST,v6]
 refine⟨dK,?_⟩
 obtain⟨u,v,Wz,hSuv⟩:=Finset.card_eq_two.mp hS2
 have Rr : ∃ a₁ a₂ : Fin k,a₁.1 < a₂.1 ∧ S={a₁,a₂}:=by
  rcases lt_or_gt_of_ne (fun h=>Wz (Fin.ext h)) with Xh | Zb
  · exact⟨u,v,Xh,hSuv⟩
  · exact⟨v,u,Zb,by rw[hSuv,Finset.pair_comm]⟩
 obtain⟨a₁,a₂,Xq,gP⟩:=Rr
 refine⟨a₁,a₂,gP,?_⟩
 by_contra Xx
 push Not at Xx
 have ua:a₁.1+1 < a₂.1:=by omega
 let m3:Fin k:=⟨a₁.1+1,by omega⟩
 have uf:a₁ ∈ S:=by simp[gP]
 have vs:a₂ ∈ S:=by simp[gP]
 have xL:m3 ∈ T:=by simp[dK]
 by_cases Pl:a₁.1=0
 ·
  have Uz:a₂.1 < k - 1:=by have:=Xx.2 Pl;omega
  let sK:Fin k:=⟨k - 1,by omega⟩
  exact hno1 ⟨a₁,m3,a₂,sK,by dsimp[m3];omega,ua,by dsimp[sK];omega,
   uf,xL,vs,by simp[dK]⟩
 ·
  let ni:Fin k:=⟨0,by omega⟩
  exact hno2 ⟨ni,a₁,m3,a₂,by dsimp[ni];omega,by dsimp[m3];omega,ua,
   by simp[dK],uf,xL,vs⟩
private lemma Gt {V:Type} [Fintype V] {G:SimpleGraph V}
  (h3conn:IsKVertexConnected G 3) (hwf:zz G)
  {x y:V} (hadj:G.Adj x y)
  {D:Type} [Fintype D] (M:DartMap D)
  (Xb:M.qj) (zl:M.zf) (xm:4 ≤ M.V)
  (d0:IsKVertexConnected M.graph 3)
  (e:{ u:V // u≠y } ≃ M.Vert)
  (he : ∀ a b,(W3 G x y hadj).Adj a b ↔ M.graph.Adj (e a) (e b))
  (qe:D) (M4:M.src qe=e ⟨x,hadj.ne⟩)
  (x9:⟨0,M.z8 (M.src qe)⟩ ∉ F3 G M e qe y)
  (k7:⟨M.qs (M.src qe) - 1,
   Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩ ∈ F3 G M e qe y) :
  ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
   M'.qj ∧ ∃ (e_G:V ≃ M'.Vert),∀ u v:V,G.Adj u v ↔ M'.graph.Adj (e_G u) (e_G v):=by
 obtain⟨ya,mX,h9,b7,t3,hA_2,hB_2,_,xC,_⟩ :=
  tT h3conn hwf hadj M Xb zl xm d0 e he qe M4
 let k:=M.qs (M.src qe)
 let M0:=F3 G M e qe x
 let F9:=F3 G M e qe y
 let r0:Fin k:=⟨0,M.z8 (M.src qe)⟩
 let J4:Fin k:=⟨k - 1,Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩
 change r0 ∉ F9 at x9
 change J4 ∈ F9 at k7
 have rQ:r0 ∈ M0:=by
  have hm:r0 ∈ M0∪F9:=by rw[t3];exact Finset.mem_univ _
  exact (Finset.mem_union.mp hm).resolve_right x9
 have qT:F9.Nonempty:=Finset.card_pos.mp (by change 2 ≤ F9.card at hB_2;omega)
 let A5:Fin k:=F9.min' qT
 have aW:A5 ∈ F9:=Finset.min'_mem F9 qT
 have aE:1 ≤ A5.1:=by
  by_contra h0
  have Xe:A5=r0:=Fin.ext (by dsimp[r0];omega)
  exact x9 (Xe ▸ aW)
 have Wg:A5.1 < k - 1:=by
  by_contra vt
  have Wr:F9 ⊆ {J4}:=by
   intro b hb
   have Yi:A5.1 ≤ b.1:=Finset.min'_le F9 b hb
   have Rq:b.1 < k:=b.2
   exact Finset.mem_singleton.mpr (Fin.ext (by dsimp[J4];omega))
  have yn:=(Finset.card_le_card Wr).trans (Finset.card_singleton J4).le
  change 2 ≤ F9.card at hB_2
  omega
 have fR : ∀ r:Fin k,r ∈ F9 ↔ A5.1 ≤ r.1:=by
  intro r;constructor
  · intro hr;exact Finset.min'_le F9 r hr
  ·
   intro hmr
   by_contra v1
   have Nb:r ∈ M0:=by
    have hm:r ∈ M0∪F9:=by rw[t3];exact Finset.mem_univ _
    exact (Finset.mem_union.mp hm).resolve_right v1
   have Qd:A5.1 < r.1:=lt_of_le_of_ne hmr (fun h=>v1 (Fin.ext h.symm ▸ aW))
   have Sv:r.1 < k - 1:=lt_of_le_of_ne (by have:=r.2;omega)
    (fun h=>v1 ((Fin.ext h:r=J4) ▸ k7))
   exact xC ⟨r0,A5,r,J4,
    aE,Qd,Sv,rQ,aW,Nb,k7⟩
 have tD : ∀ r:Fin k,
   r ∈ M0 ↔ r.1 < A5.1 ∨ (r=A5 ∧ A5 ∈ M0) ∨ (r=J4 ∧ J4 ∈ M0):=by
  intro r;constructor
  ·
   intro yx
   by_cases Xh:r.1 < A5.1
   · exact Or.inl Xh
   ·
    by_cases Yd:r=A5
    · exact Or.inr (Or.inl ⟨Yd,Yd ▸ yx⟩)
    ·
     by_cases Xo:r=J4
     · exact Or.inr (Or.inr ⟨Xo,Xo ▸ yx⟩)
     ·
      exfalso
      have h1:A5.1 < r.1:=lt_of_le_of_ne (by omega) (fun h=>Yd (Fin.ext h.symm))
      have h2:r.1 < k - 1:=lt_of_le_of_ne (by have:=r.2;omega)
       (fun h=>Xo (Fin.ext h))
      exact xC ⟨r0,A5,r,J4,aE,h1,h2,rQ,aW,yx,k7⟩
  ·
   rintro (Xh | ⟨rfl,hmA⟩ | ⟨rfl,hkA⟩)
   ·
    have v1:r ∉ F9:=fun h=>by have:=(fR r).mp h;omega
    have hm:r ∈ M0∪F9:=by rw[t3];exact Finset.mem_univ _
    exact (Finset.mem_union.mp hm).resolve_right v1
   · exact hmA
   · exact hkA
 let qq:=(M.σ ^ A5.1) qe
 have L4:qe≠qq:=fun h=>by
  change (M.σ ^ 0) qe=(M.σ ^ A5.1) qe at h
  have:=(M.ql qe (by omega) (by omega)).mp h;omega
 obtain⟨D7,H0,Lk,zt,bF,lL,X9,Sq,qD,
  Ny,lK,Mh,Cl⟩ :=
  M.Au Xb zl qe aE (by omega:A5.1 < k)
 let qh:=M.S1 qe qq
 have Vf:5 ≤ qh.V:=by change qh.V=M.V+1 at Lk;omega
 let w : ℕ → M.Vert:=fun r=>M.dst ((M.σ ^ r) qe)
 have zw : ∀ r,w r≠M.src qe:=fun r h =>
  zl.1 ((M.σ ^ r) qe) ((M.q4 r qe).trans h.symm)
 have pV : ∀ x:D,qh.φ (some (some x)) =
   if M.φ x=qe then some none else if M.φ x=qq then none else some (some (M.φ x)):=by
  intro x
  rw[M.cT qe qq L4]
  dsimp only[qc]
  by_cases h1:M.φ x=qe
  · simp[h1]
  · by_cases h2:M.φ x=qq <;> simp[h1,h2,L4.symm]
 let J6:Option (Option D):=none
 let W6:Option (Option D):=some (some (M.φ qq))
 have s8:M.src (M.φ qq)=w A5.1:=M.src_φ qq
 have Kk:qh.φ (qh.φ J6)=W6:=by
  have Zl:qh.φ J6=some (some qq):=by
   rw[M.cT qe qq L4];simp[J6,qc]
  have Wt:M.φ qq≠qe:=fun h=>zw A5.1 (by rw[← s8,h])
  have Ww:M.φ qq≠qq:=fun h =>
   zw A5.1 (by rw[← s8,h];exact M.q4 A5.1 qe)
  rw[Zl,pV qq];simp[Wt,Ww,W6]
 have jP:qh.src W6=zt ⟨w A5.1,zw A5.1⟩:=by
  have:=qD (M.φ qq) (by rw[s8];exact zw A5.1)
  exact this.trans (congrArg zt (Subtype.ext s8))
 let k6:Option (Option D):=some (some (M.α ((M.σ ^ (k - 1)) qe)))
 let b1:Option (Option D):=some none
 let T4:Option (Option D):=some (some qe)
 have tK:qh.φ k6=b1:=by
  rw[pV]
  have Eh:M.φ (M.α ((M.σ ^ (k - 1)) qe))=qe:=by
   change M.σ (M.α (M.α ((M.σ ^ (k - 1)) qe)))=qe
   rw[M.α_sq,← m9,← pow_succ',show k - 1+1=k by omega]
   exact (M.qt qe).1
  simp[Eh,b1]
 have wG:qh.φ b1=T4:=by
  rw[M.cT qe qq L4];simp[b1,T4,qc,L4]
 have nP:qh.src k6=zt ⟨w (k - 1),zw (k - 1)⟩ :=
  qD (M.α ((M.σ ^ (k - 1)) qe)) (zw (k - 1))
 have qY:qh.src T4=qh.src none:=by
  have hσn:qh.σ none=some (some qe):=by
   change (qc (qc M.σ qe) (some qq))
    (Equiv.swap none (some none) none)=some (some qe)
   simp[qc,L4]
  exact (qa qh.σ T4 none).mpr
   (Equiv.Perm.SameCycle.symm ⟨1,by simpa[T4] using hσn⟩)
 have Lg : ∃ (A8:Type) (_ : Fintype A8) (qi:DartMap A8) (ze:qh.Vert ≃ qi.Vert)
   (b3 f3:A8),
   qi.qj ∧ qi.zf ∧ 3 ≤ qi.V ∧
   qi.φ (qi.φ b3)=f3 ∧
   qi.src b3=ze (zt ⟨w (k - 1),zw (k - 1)⟩) ∧
   qi.src f3=ze (qh.src none) ∧
   (∀ u v:qh.Vert,qi.graph.Adj (ze u) (ze v) ↔
    qh.graph.Adj u v ∨
     (A5 ∈ M0 ∧ ((u=qh.src none ∧ v=zt ⟨w A5.1,zw A5.1⟩) ∨
           (u=zt ⟨w A5.1,zw A5.1⟩ ∧ v=qh.src none)))):=by
  by_cases hmA:A5 ∈ M0
  ·
   have mD : ¬ qh.graph.Adj (qh.src J6) (qh.src W6):=by
    rw[jP,lK]
    rintro⟨r,hr,hwr⟩
    have:=z2 M zl qe (by omega:A5.1 < k) (by omega:r < k) hwr
    omega
   have p7:qh.src J6≠qh.src W6:=by
    rw[jP];exact (X9 _).1.symm
   obtain⟨E6,H7,Vs,ze,pN,G6,Lo⟩ :=
    qh.qN D7 H0 (by omega) J6 W6 Kk p7 mD
   have zA:T4≠W6:=fun h=>by
    have Du:qe=M.φ qq:=Option.some.inj (Option.some.inj h)
    exact zw A5.1 (by rw[← s8,← Du])
   refine⟨Option (Option (Option (Option D))),inferInstance,qh.qg J6 W6,ze,
    some (some k6),some (some T4),E6,H7,by omega,
    Lo k6 b1 T4 tK wG (by simp[b1,J6]) (by simp[b1,W6])
     (by simp[T4,J6]) zA,
    (pN k6).symm.trans (congrArg ze nP),
    (pN T4).symm.trans (congrArg ze qY),
    fun u v => ?_⟩
   rw[G6 u v,jP]
   simp[J6,hmA]
  ·
   refine⟨Option (Option D),inferInstance,qh,Equiv.refl qh.Vert,
    k6,T4,D7,H0,by omega,
    by rw[tK,wG],nP,qY,fun u v => ?_⟩
   simp[hmA]
 obtain⟨A8,_,qi,ze,b3,f3,E6,H7,Mk,Cm,gH,fZ,G6⟩:=Lg
 have Cf : ∃ (g6:Type) (_ : Fintype g6) (B1:DartMap g6) (J1:qi.Vert ≃ B1.Vert),
   B1.qj ∧
   (∀ u v:qi.Vert,B1.graph.Adj (J1 u) (J1 v) ↔
    qi.graph.Adj u v ∨
     (J4 ∈ M0 ∧
      ((u=ze (qh.src none) ∧ v=ze (zt ⟨w (k - 1),zw (k - 1)⟩)) ∨
      (u=ze (zt ⟨w (k - 1),zw (k - 1)⟩) ∧ v=ze (qh.src none))))):=by
  by_cases hkA:J4 ∈ M0
  ·
   have Qj:w (k - 1)≠w A5.1:=fun h=>by
    have:=z2 M zl qe (by omega:k - 1 < k) (by omega:A5.1 < k) h
    omega
   have gV : ¬ qi.graph.Adj (qi.src b3) (qi.src f3):=by
    rw[gH,fZ,qi.graph.adj_comm,G6]
    rintro (hadj1 | ⟨_,(⟨_,h2⟩ | ⟨h1,_⟩)⟩)
    ·
     obtain⟨r,hr,hwr⟩:=(lK ⟨w (k - 1),zw (k - 1)⟩).mp hadj1
     have:=z2 M zl qe (by omega:k - 1 < k) (by omega:r < k) hwr
     omega
    ·
     have Xd:w (k - 1)=w A5.1:=congrArg Subtype.val (bF h2)
     exact Qj Xd
    · exact (X9 _).1 h1.symm
   have aB:qi.src b3≠qi.src f3:=by
    rw[gH,fZ,ze.injective.ne_iff]
    exact (X9 _).1
   obtain⟨U8,_,_,J1,_,V5,_⟩ :=
    qi.qN E6 H7 Mk b3 f3 Cm aB gV
   refine⟨Option (Option A8),inferInstance,qi.qg b3 f3,J1,U8,fun u v => ?_⟩
   rw[V5 u v,gH,fZ]
   simp only[hkA,true_and]
   tauto
  ·
   refine⟨A8,inferInstance,qi,Equiv.refl qi.Vert,E6,fun u v => ?_⟩
   simp[hkA]
 obtain⟨g6,_,B1,J1,U8,V5⟩:=Cf
 let vx:B1.Vert:=J1 (ze (qh.src none))
 let vy:B1.Vert:=J1 (ze (qh.src (some none)))
 have xl:vx≠vy:=fun h=>lL (ze.injective (J1.injective h))
 let l5:{ u:V // u≠x ∧ u≠y } → { m:M.Vert // m≠M.src qe } :=
  fun u=>⟨e ⟨u.1,u.2.2⟩,fun h =>
   u.2.1 (congrArg Subtype.val (e.injective (h.trans M4)))⟩
 let φ : { u:V // u≠x ∧ u≠y } → B1.Vert:=fun u=>J1 (ze (zt (l5 u)))
 have c8:Function.Injective φ := fun u v h=>by
  have Wr:=bF (ze.injective (J1.injective h))
  have Wq:(⟨u.1,u.2.2⟩:{ u:V // u≠y })=⟨v.1,v.2.2⟩ :=
   e.injective (congrArg Subtype.val Wr)
  exact Subtype.ext (congrArg (Subtype.val:{ u:V // u≠y } → V) Wq)
 have U5 : ∀ u,φ u≠vx ∧ φ u≠vy:=fun u =>
  ⟨fun h=>(X9 (l5 u)).1 (ze.injective (J1.injective h)),
  fun h=>(X9 (l5 u)).2 (ze.injective (J1.injective h))⟩
 have Li : ∀ v:B1.Vert,v=vx ∨ v=vy ∨ ∃ u,v = φ u:=by
  intro v
  let D6:=ze.symm (J1.symm v)
  have e6:v=J1 (ze D6):=by simp[D6]
  rcases Sq D6 with hvx1 | hvy1 | ⟨m,hm⟩
  ·
   change D6=qh.src none at hvx1
   exact Or.inl (e6.trans (by rw[hvx1]))
  ·
   change D6=qh.src (some none) at hvy1
   exact Or.inr (Or.inl (e6.trans (by rw[hvy1])))
  ·
   let uH:=e.symm m.1
   have Yy:uH.1≠x:=fun h=>m.2 (by
    have hs:uH=⟨x,hadj.ne⟩:=Subtype.ext h
    exact (e.apply_symm_apply m.1).symm.trans ((congrArg e hs).trans M4.symm))
   refine Or.inr (Or.inr ⟨⟨uH.1,Yy,uH.2⟩,?_⟩)
   rw[e6,hm]
   dsimp[φ,l5]
   congr 3
   exact Subtype.ext (by simp[uH])
 have Jj:B1.graph.Adj vx vy:=by
  dsimp[vx,vy];rw[V5,G6];exact Or.inl (Or.inl Ny)
 obtain⟨e_G,he_G⟩:=lY hadj xl Jj φ c8 U5 Li
  (fun u=>by
   dsimp[vx,φ]
   rw[V5,G6,lK]
   have qR : ∀ m,zt m≠qh.src none:=fun m=>(X9 m).1
   constructor
   ·
    rintro ((⟨r,hr,hwr⟩ | ⟨hmA,⟨_,h2⟩ | ⟨h1,_⟩⟩) | ⟨hkA,⟨_,h2⟩ | ⟨h1,_⟩⟩)
    ·
     have P8:u.1=A2 M e qe ⟨r,by omega⟩:=by
      dsimp[A2,l5] at hwr ⊢;rw[← hwr,e.symm_apply_apply]
     have yx:(⟨r,by omega⟩:Fin k) ∈ M0:=(tD _).mpr (Or.inl hr)
     rw[P8];exact (Finset.mem_filter.mp yx).2
    ·
     have Wr:=bF h2
     have P8:u.1=A2 M e qe A5:=by
      have e6:e ⟨u.1,u.2.2⟩=M.dst ((M.σ ^ A5.1) qe):=congrArg Subtype.val Wr
      dsimp[A2];rw[← e6,e.symm_apply_apply]
     rw[P8];exact (Finset.mem_filter.mp hmA).2
    · exact (qR _ h1.symm).elim
    ·
     have Wr:=bF (ze.injective h2)
     have P8:u.1=A2 M e qe J4:=by
      have e6:e ⟨u.1,u.2.2⟩=M.dst ((M.σ ^ (k - 1)) qe):=congrArg Subtype.val Wr
      dsimp[A2,J4];rw[← e6,e.symm_apply_apply]
     rw[P8];exact (Finset.mem_filter.mp hkA).2
    · exact (qR _ (ze.injective h1).symm).elim
   ·
    intro Yb
    obtain⟨r,P8⟩:=(b7 u.1 u.2.1 u.2.2).mp (Or.inl Yb)
    have yx:r ∈ M0:=Finset.mem_filter.mpr ⟨Finset.mem_univ r,P8 ▸ Yb⟩
    have v3:e ⟨u.1,u.2.2⟩=w r.1:=by
     have Wr:(⟨u.1,u.2.2⟩:{ u:V // u≠y })=e.symm (w r.1):=Subtype.ext P8
     rw[Wr,e.apply_symm_apply]
    rcases (tD r).mp yx with Xh | ⟨rfl,hmA⟩ | ⟨rfl,hkA⟩
    · exact Or.inl (Or.inl ⟨r.1,Xh,v3⟩)
    · exact Or.inl (Or.inr ⟨hmA,Or.inl ⟨rfl,congrArg zt (Subtype.ext v3)⟩⟩)
    · exact Or.inr ⟨hkA,Or.inl ⟨rfl,congrArg (ze ∘ zt) (Subtype.ext v3)⟩⟩)
  (fun u=>by
   dsimp[vy,φ]
   rw[V5,G6,Mh]
   have Jy:ze (qh.src (some none))≠ze (qh.src none) :=
    ze.injective.ne lL.symm
   have qH : ∀ m,qh.src (some none)≠zt m:=fun m=>(X9 m).2.symm
   have Rj : ∀ m,ze (qh.src (some none))≠ze (zt m) :=
    fun m=>ze.injective.ne (qH m)
   constructor
   ·
    rintro ((⟨r,hmr,Xo,hwr⟩ | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩) | ⟨_,⟨h1,_⟩ | ⟨h1,_⟩⟩)
    ·
     have P8:u.1=A2 M e qe ⟨r,Xo⟩:=by
      dsimp[A2,l5] at hwr ⊢;rw[← hwr,e.symm_apply_apply]
     have vc:(⟨r,Xo⟩:Fin k) ∈ F9:=(fR _).mpr hmr
     rw[P8];exact (Finset.mem_filter.mp vc).2
    · exact (lL h1.symm).elim
    · exact (qH _ h1).elim
    · exact (Jy h1).elim
    · exact (Rj _ h1).elim
   ·
    intro Zu
    obtain⟨r,P8⟩:=(b7 u.1 u.2.1 u.2.2).mp (Or.inr Zu)
    have vc:r ∈ F9:=Finset.mem_filter.mpr ⟨Finset.mem_univ r,P8 ▸ Zu⟩
    have v3:e ⟨u.1,u.2.2⟩=w r.1:=by
     have Wr:(⟨u.1,u.2.2⟩:{ u:V // u≠y })=e.symm (w r.1):=Subtype.ext P8
     rw[Wr,e.apply_symm_apply]
    exact Or.inl (Or.inl ⟨r.1,(fR r).mp vc,r.2,v3⟩))
  (fun u v=>by
   dsimp[φ]
   rw[V5,G6,Cl]
   have Wt : ∀ m,zt m≠qh.src none:=fun m=>(X9 m).1
   have Ww : ∀ m,ze (zt m)≠ze (qh.src none):=fun m=>ze.injective.ne (Wt m)
   constructor
   ·
    rintro ((hM | ⟨_,⟨h1,_⟩ | ⟨_,h2⟩⟩) | ⟨_,⟨h1,_⟩ | ⟨_,h2⟩⟩)
    · exact (g5 G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2).mp ((he _ _).mpr hM)
    · exact (Wt _ h1).elim
    · exact (Wt _ h2).elim
    · exact (Ww _ h1).elim
    · exact (Ww _ h2).elim
   ·
    intro Wz
    exact Or.inl (Or.inl ((he _ _).mp
     ((g5 G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2).mpr Wz))))
 exact⟨g6,inferInstance,B1,U8,e_G,he_G⟩
lemma Ae {V:Type} [Fintype V] (G:SimpleGraph V)
  (hV5:5 ≤ Fintype.card V) (h3conn:IsKVertexConnected G 3) (hwf:zz G)
  (ih : ∀ (W:Type) [Fintype W] (H:SimpleGraph W),
   2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
   ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
    M.qj ∧ ∃ (e:W ≃ M.Vert),∀ u v:W,H.Adj u v ↔ M.graph.Adj (e u) (e v)) :
  ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
   M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 obtain⟨x,y,hadj,nQ⟩:=Mf G hV5 h3conn
 let H:=W3 G x y hadj
 have Fs:Fintype.card { u:V // u≠y }=Fintype.card V - 1:=by
  have hc:=Finset.card_erase_of_mem (Finset.mem_univ y)
  rw[Finset.card_univ] at hc
  have hf:Fintype.card { u:V // u≠y }=(Finset.univ.erase y).card:=by
   rw[Fintype.card_subtype]
   congr 1;ext u;simp[and_comm]
  omega
 have An:H.Connected:=by
  have vr:=nQ.2 ∅ (by simp)
  let ky:H ≃g H.induce ((↑(∅ : Finset { u:V // u≠y }):Set { u:V // u≠y })ᶜ) :=
   ⟨⟨fun u=>⟨u,by simp⟩,fun u=>u.1,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  exact ky.connected_iff.mpr vr
 have Tz:zz H:=qa8 (Rz G x y hadj) hwf
 obtain⟨Go,_,t0,n8,K6,kP⟩:=ih { u:V // u≠y } H (by omega) (by omega) An Tz
 have Wb:4 ≤ t0.V:=by
  rw[DartMap.V,qd,← Fintype.card_congr K6];omega
 obtain⟨D,_,M,Xb,zl,e_s,he_s⟩ :=
  Triangulate.dB t0 n8 (by omega)
 let e:{ u:V // u≠y } ≃ M.Vert:=K6.trans e_s
 have he : ∀ a b,H.Adj a b ↔ M.graph.Adj (e a) (e b):=fun a b =>
  (kP a b).trans (he_s (K6 a) (K6 b))
 have xm:4 ≤ M.V:=by
  rw[DartMap.V,qd,← Fintype.card_congr e];omega
 have d0:IsKVertexConnected M.graph 3 :=
  Hw ⟨e,fun {a b}=>(he a b).symm⟩ 3 nQ
 let xg:{ u:V // u≠y }:=⟨x,hadj.ne⟩
 let z:M.Vert:=e xg
 let qk:D:=Quot.out z
 have c0:M.src qk=z:=Quot.out_eq z
 obtain⟨pS,Vx,Uf,cU,tN,Ju,Ax,wD,tM,sB⟩ :=
  tT h3conn hwf hadj M Xb zl xm d0 e he qk c0
 let E3:=M.qs (M.src qk)
 let L5:=F3 G M e qk x
 let K3:=F3 G M e qk y
 have wM : ∀ (a₁ a₂ : Fin E3),
   (a₂.1=a₁.1+1 ∨ (a₁.1=0 ∧ a₂.1=E3 - 1)) →
   ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
    M'.qj ∧
    ∃ (ι : M.Vert ↪ M'.Vert) (v_new:M'.Vert),
     (∀ u:M.Vert,ι u≠v_new) ∧
     (∀ v:M'.Vert,v=v_new ∨ ∃ u:M.Vert,v = ι u) ∧
     (∀ u v:M.Vert,M'.graph.Adj (ι u) (ι v) ↔ M.graph.Adj u v) ∧
     (∀ u:M.Vert,M'.graph.Adj v_new (ι u) ↔
      u=z ∨ u=M.dst ((M.σ ^ a₁.1) qk) ∨ u=M.dst ((M.σ ^ a₂.1) qk)):=by
  intro a₁ a₂ hcons
  let j1 : ℕ := if a₂.1=a₁.1+1 then a₂.1 else 0
  let Xn:D:=(M.σ ^ j1) qk
  have sP:M.src Xn=z:=(M.q4 j1 qk).trans c0
  have S2:M.σ Xn≠Xn:=fun h=>by
   have D1:(M.σ ^ 1) Xn=(M.σ ^ 0) Xn:=by simpa using h
   have Uc:M.qs (M.src Xn)=E3:=by rw[sP,← c0]
   have:=(M.ql Xn (by omega) (by omega)).mp D1
   omega
  obtain⟨D',_,M',Xm,_,ι,v_new,D2,hsurj',f4,zF⟩ :=
   pD M Xb zl (by omega) Xn S2
  have mC : ∀ u:M.Vert,
    (u=M.dst Xn ∨ u=M.dst (M.σ⁻¹ Xn)) ↔
     (u=M.dst ((M.σ ^ a₁.1) qk) ∨ u=M.dst ((M.σ ^ a₂.1) qk)):=by
   intro u
   rcases hcons with hsucc | ⟨ha10,ha2k⟩
   ·
    have xi:j1=a₁.1+1:=by simp[j1,hsucc]
    have aN:Xn=(M.σ ^ a₂.1) qk:=by simp[Xn,xi,hsucc]
    have fM:M.σ⁻¹ Xn=(M.σ ^ a₁.1) qk:=by
     apply M.σ.injective
     have lX:M.σ (M.σ⁻¹ Xn)=Xn:=by simp
     rw[lX]
     simp[Xn,xi,pow_succ',m9]
    rw[fM,aN,or_comm]
   ·
    have Pb:a₂.1≠a₁.1+1:=by omega
    have xi:j1=0:=by simp[j1,Pb]
    have aN:Xn=(M.σ ^ a₁.1) qk:=by simp[Xn,xi,ha10]
    have fM:M.σ⁻¹ Xn=(M.σ ^ a₂.1) qk:=by
     apply M.σ.injective
     have lX:M.σ (M.σ⁻¹ Xn)=Xn:=by simp
     rw[lX,aN,ha10,pow_zero,ha2k,
      ← m9,← pow_succ',show E3 - 1+1=E3 by omega]
     exact (M.qt qk).1.symm
    rw[fM,aN]
  refine⟨D',inferInstance,M',Xm,ι,v_new,D2,hsurj',f4,fun u => ?_⟩
  rw[zF u,sP,mC u]
 by_cases jB:L5 ⊆ K3
 ·
  have Fv:L5.card=2:=by
   have Fe:(L5∩K3).card=L5.card:=congrArg Finset.card (Finset.inter_eq_left.mpr jB)
   change 2 ≤ L5.card at Ju
   change (L5∩K3).card ≤ 2 at wD
   omega
  obtain⟨zW,a₁,a₂,fE,hcons⟩ :=
   xG pS L5 K3 jB tN Fv tM sB
  obtain⟨D',_,M',Xm,ι,x',D2,hsurj',f4,vG⟩:=wM a₁ a₂ hcons
  let φ : { u:V // u≠x ∧ u≠y } → M'.Vert:=fun u => ι (e ⟨u.1,u.2.2⟩)
  have c8:Function.Injective φ := fun u v h=>by
   have Wq:=e.injective (ι.injective h)
   exact Subtype.ext (congrArg (Subtype.val:{ u:V // u≠y } → V) Wq)
  have U5 : ∀ u,φ u≠x' ∧ φ u ≠ ι z:=fun u =>
   ⟨D2 _,fun h=>u.2.1 (congrArg Subtype.val (e.injective (ι.injective h)))⟩
  have eW : ∀ w:M'.Vert,w=x' ∨ w = ι z ∨ ∃ u,w = φ u:=by
   intro w
   rcases hsurj' w with rfl | ⟨m,rfl⟩
   · exact Or.inl rfl
   ·
    by_cases hmz:m=z
    · exact Or.inr (Or.inl (congrArg ι hmz))
    ·
     let uH:=e.symm m
     have Yy:uH.1≠x:=fun h=>hmz (by
      have hs:uH=xg:=Subtype.ext h
      simpa[uH,z] using congrArg e hs)
     exact Or.inr (Or.inr ⟨⟨uH.1,Yy,uH.2⟩,by simp[φ,uH]⟩)
  obtain⟨e_G,he_G⟩:=lY hadj
   (D2 z).symm ((vG z).mpr (Or.inl rfl)) φ c8 U5 eW
   (fun u=>by
    dsimp[φ]
    rw[vG]
    have wj:e ⟨u.1,u.2.2⟩≠z:=fun h =>
     u.2.1 (congrArg Subtype.val (e.injective h))
    constructor
    ·
     rintro (hz | h1 | h2)
     · exact (wj hz).elim
     ·
      have F8:u.1=A2 M e qk a₁ := by
       dsimp[A2];rw[← h1,e.symm_apply_apply]
      have my:a₁ ∈ L5:=by simp[fE]
      rw[F8];exact (Finset.mem_filter.mp my).2
     ·
      have F8:u.1=A2 M e qk a₂ := by
       dsimp[A2];rw[← h2,e.symm_apply_apply]
      have mq:a₂ ∈ L5:=by simp[fE]
      rw[F8];exact (Finset.mem_filter.mp mq).2
    ·
     intro Yb
     obtain⟨r,F8⟩:=(cU u.1 u.2.1 u.2.2).mp (Or.inl Yb)
     have yx:r ∈ L5:=Finset.mem_filter.mpr ⟨Finset.mem_univ r,F8 ▸ Yb⟩
     have m4:e ⟨u.1,u.2.2⟩=M.dst ((M.σ ^ r.1) qk):=by
      have Wr:(⟨u.1,u.2.2⟩:{ u:V // u≠y })=e.symm (M.dst ((M.σ ^ r.1) qk)) :=
       Subtype.ext F8
      rw[Wr,e.apply_symm_apply]
     rcases (by simpa[fE] using yx:r=a₁ ∨ r=a₂) with rfl | rfl
     · exact Or.inr (Or.inl m4)
     · exact Or.inr (Or.inr m4))
   (fun u=>by
    dsimp[φ]
    rw[f4,← he xg ⟨u.1,u.2.2⟩,kF G hadj u.1 u.2.1 u.2.2]
    constructor
    ·
     intro hor
     obtain⟨r,F8⟩:=(cU u.1 u.2.1 u.2.2).mp hor
     have vc:r ∈ K3:=by simp[zW]
     rw[F8];exact (Finset.mem_filter.mp vc).2
    · exact Or.inr)
   (fun u v=>by
    dsimp[φ];rw[f4,← he,g5 G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2])
  exact⟨D',inferInstance,M',Xm,e_G,he_G⟩
 ·
  by_cases gL:K3 ⊆ L5
  ·
   have Lf:K3.card=2:=by
    have Fe:(L5∩K3).card=K3.card:=congrArg Finset.card (Finset.inter_eq_right.mpr gL)
    change 2 ≤ K3.card at Ax
    change (L5∩K3).card ≤ 2 at wD
    omega
   obtain⟨Ty,E9,G1,fW,hcons⟩ :=
    xG pS K3 L5 gL (by rw[Finset.union_comm];exact tN)
     Lf sB tM
   obtain⟨D',_,M',Xm,ι,y',D2,hsurj',f4,pB⟩:=wM E9 G1 hcons
   let φ : { u:V // u≠x ∧ u≠y } → M'.Vert:=fun u => ι (e ⟨u.1,u.2.2⟩)
   have c8:Function.Injective φ := fun u v h=>by
    have Wq:=e.injective (ι.injective h)
    exact Subtype.ext (congrArg (Subtype.val:{ u:V // u≠y } → V) Wq)
   have U5 : ∀ u,φ u ≠ ι z ∧ φ u≠y' := fun u =>
    ⟨fun h=>u.2.1 (congrArg Subtype.val (e.injective (ι.injective h))),D2 _⟩
   have eW : ∀ w:M'.Vert,w = ι z ∨ w=y' ∨ ∃ u,w = φ u:=by
    intro w
    rcases hsurj' w with rfl | ⟨m,rfl⟩
    · exact Or.inr (Or.inl rfl)
    ·
     by_cases hmz:m=z
     · exact Or.inl (congrArg ι hmz)
     ·
      let uH:=e.symm m
      have Yy:uH.1≠x:=fun h=>hmz (by
       have hs:uH=xg:=Subtype.ext h
       simpa[uH,z] using congrArg e hs)
      exact Or.inr (Or.inr ⟨⟨uH.1,Yy,uH.2⟩,by simp[φ,uH]⟩)
   obtain⟨e_G,he_G⟩:=lY hadj
    (D2 z) (((pB z).mpr (Or.inl rfl)).symm) φ c8 U5 eW
    (fun u=>by
     dsimp[φ]
     rw[f4,← he xg ⟨u.1,u.2.2⟩,kF G hadj u.1 u.2.1 u.2.2]
     constructor
     ·
      intro hor
      obtain⟨r,F8⟩:=(cU u.1 u.2.1 u.2.2).mp hor
      have yx:r ∈ L5:=by simp[Ty]
      rw[F8];exact (Finset.mem_filter.mp yx).2
     · exact Or.inl)
    (fun u=>by
     dsimp[φ]
     rw[pB]
     have wj:e ⟨u.1,u.2.2⟩≠z:=fun h =>
      u.2.1 (congrArg Subtype.val (e.injective h))
     constructor
     ·
      rintro (hz | h1 | h2)
      · exact (wj hz).elim
      ·
       have F8:u.1=A2 M e qk E9:=by
        dsimp[A2];rw[← h1,e.symm_apply_apply]
       have ju:E9 ∈ K3:=by simp[fW]
       rw[F8];exact (Finset.mem_filter.mp ju).2
      ·
       have F8:u.1=A2 M e qk G1:=by
        dsimp[A2];rw[← h2,e.symm_apply_apply]
       have km:G1 ∈ K3:=by simp[fW]
       rw[F8];exact (Finset.mem_filter.mp km).2
     ·
      intro Zu
      obtain⟨r,F8⟩:=(cU u.1 u.2.1 u.2.2).mp (Or.inr Zu)
      have vc:r ∈ K3:=Finset.mem_filter.mpr ⟨Finset.mem_univ r,F8 ▸ Zu⟩
      have m4:e ⟨u.1,u.2.2⟩=M.dst ((M.σ ^ r.1) qk):=by
       have Wr:(⟨u.1,u.2.2⟩:{ u:V // u≠y })=e.symm (M.dst ((M.σ ^ r.1) qk)) :=
        Subtype.ext F8
       rw[Wr,e.apply_symm_apply]
      rcases (by simpa[fW] using vc:r=E9 ∨ r=G1) with rfl | rfl
      · exact Or.inr (Or.inl m4)
      · exact Or.inr (Or.inr m4))
    (fun u v=>by
     dsimp[φ];rw[f4,← he,g5 G hadj u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2])
   exact⟨D',inferInstance,M',Xm,e_G,he_G⟩
  ·
   obtain⟨r_out,_,Un⟩:=Finset.not_subset.mp jB
   obtain⟨r_in,Uu,_⟩:=Finset.not_subset.mp gL
   have f0:0 < E3:=by omega
   let P : ℕ → Prop:=fun t=>(⟨(r_in.1+t) % E3,Nat.mod_lt _ f0⟩:Fin E3) ∈ K3
   have pp:P 0:=by
    change (⟨(r_in.1+0) % E3,Nat.mod_lt _ f0⟩:Fin E3) ∈ K3
    have hf:(⟨(r_in.1+0) % E3,Nat.mod_lt _ f0⟩:Fin E3)=r_in :=
     Fin.ext (Nat.mod_eq_of_lt r_in.2)
    rwa[hf]
   have px : ¬ P (r_out.1+E3 - r_in.1):=by
    dsimp[P]
    have hf:(⟨(r_in.1+(r_out.1+E3 - r_in.1)) % E3,Nat.mod_lt _ f0⟩:Fin E3)=r_out:=by
     apply Fin.ext;dsimp
     have Ys:=r_in.2;have yc:=r_out.2
     rw[show r_in.1+(r_out.1+E3 - r_in.1)=r_out.1+E3 by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt yc]
    rwa[hf]
   obtain⟨l3,Tt,Dz⟩:=vS P pp _ px
   let m6 : ℕ := (r_in.1+(l3+1)) % E3
   let qe:D:=(M.σ ^ m6) qk
   have M4:M.src qe=z:=(M.q4 m6 qk).trans c0
   have mV:M.qs (M.src qe)=E3:=by rw[M4,← c0]
   have Ci : ∀ n : ℕ,(M.σ ^ n) qk=(M.σ ^ (n % E3)) qk:=by
    intro n
    have Xl:=(M.qt qk).1
    have Xc : ∀ q : ℕ,(M.σ ^ (E3 * q)) qk=qk:=by
     intro q;induction q with
     | zero=>simp
     | succ q ihq=>rw[Nat.mul_succ,pow_add,m9,Xl,ihq]
    conv_lhs=>rw[← Nat.div_add_mod n E3,add_comm,pow_add,m9,Xc]
   have x9:⟨0,M.z8 (M.src qe)⟩ ∉ F3 G M e qe y:=by
    intro Xk
    have tC:G.Adj y (A2 M e qe ⟨0,M.z8 (M.src qe)⟩) :=
     (Finset.mem_filter.mp Xk).2
    have Pj:A2 M e qe ⟨0,M.z8 (M.src qe)⟩ =
      A2 M e qk ⟨m6,Nat.mod_lt _ f0⟩:=by
     simp[A2,qe]
    rw[Pj] at tC
    exact Dz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tC⟩)
   have k7:⟨M.qs (M.src qe) - 1,
     Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩ ∈ F3 G M e qe y:=by
    have Lx:G.Adj y (A2 M e qk ⟨(r_in.1+l3) % E3,Nat.mod_lt _ f0⟩) :=
     (Finset.mem_filter.mp Tt).2
    have Ry:A2 M e qe ⟨M.qs (M.src qe) - 1,
      Nat.sub_lt (M.z8 (M.src qe)) Nat.one_pos⟩ =
      A2 M e qk ⟨(r_in.1+l3) % E3,Nat.mod_lt _ f0⟩:=by
     dsimp[A2,qe]
     congr 3
     rw[← m9,← pow_add,Ci]
     have Wy:(M.qs (M.src qe) - 1+m6) % E3=(r_in.1+l3) % E3:=by
      dsimp[m6]
      rw[mV,Nat.add_mod (E3 - 1),Nat.mod_mod,← Nat.add_mod,
       show (E3 - 1)+(r_in.1+(l3+1))=(r_in.1+l3)+E3 by omega,
       Nat.add_mod_right]
     rw[Wy]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ry.symm ▸ Lx⟩
   exact Gt h3conn hwf hadj M Xb zl xm d0 e he
    qe M4 x9 k7
theorem qhk :
  ∀ (n : ℕ) (V:Type) [Fintype V] (G:SimpleGraph V),
   Fintype.card V=n → 2 ≤ n → G.Connected → zz G →
   ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
    M.qj ∧ ∃ (e:V ≃ M.Vert),∀ u v:V,G.Adj u v ↔ M.graph.Adj (e u) (e v):=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V _ G E5 hn2 B2 hwf
  have nb : ∀ (W:Type) [Fintype W] (H:SimpleGraph W),
    2 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.Connected → zz H →
    ∃ (D:Type) (_ : Fintype D) (M:DartMap D),
     M.qj ∧ ∃ (e:W ≃ M.Vert),∀ u v:W,H.Adj u v ↔ M.graph.Adj (e u) (e v) :=
   fun W _ H hW2 hWlt hHconn hHwf =>
    ih (Fintype.card W) (E5 ▸ hWlt) W H rfl hW2 hHconn hHwf
  by_cases h2:n=2
  · exact Gd G (E5.trans h2) B2
  ·
   have Ym:3 ≤ Fintype.card V:=by omega
   by_cases ke:IsKVertexConnected G 2
   ·
    by_cases h3:n=3
    · exact El G (E5.trans h3) ke
    ·
     have Zp:4 ≤ Fintype.card V:=by omega
     by_cases ya:IsKVertexConnected G 3
     ·
      by_cases h4:n=4
      · exact Rf G (E5.trans h4) ya
      · exact Ae G (by omega) ya hwf nb
     · exact Mt G Zp ke ya hwf nb
   · exact Cc G Ym B2 ke hwf nb
end
end A6
namespace SH
open SimpleGraph OMA.S_opg_high_connectivity_no_k_n
section GH
variable {V:Type} [Fintype V] (G:SimpleGraph V)
def Hi (x:V) (A:Set V):Prop := ∃ y ∈ A,G.Adj x y
def Jo (A B:Set V):Prop := ∃ x ∈ A,Hi G x B
omit [Fintype V] in
lemma jS {A B:Set V}:Jo G A B → Jo G B A:=by
 rintro⟨x,hx,y,hy,h⟩
 exact⟨y,hy,x,hx,h.symm⟩
omit [Fintype V] in
lemma jM {A A' B B' : Set V} (hA:A ⊆ A') (hB:B ⊆ B') (h:Jo G A B) :
  Jo G A' B' := by
 rcases h with ⟨x,hx,y,hy,hxy⟩
 exact⟨x,hA hx,y,hB hy,hxy⟩
omit [Fintype V] in
lemma sC (v:V):(G.induce ({v}:Set V)).Connected:=by
 rw[SimpleGraph.connected_iff]
 refine⟨fun a b => ?_,⟨⟨v,rfl⟩⟩⟩
 have hab:a=b:=Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
  (Set.mem_singleton_iff.mp b.2).symm)
 rw[hab]
lemma cI {U:Set V} (hu:U.Nonempty) :
  ∃ T ⊆ U,(G.induce T).Connected ∧ ∀ x ∈ T,∀ y ∈ U,G.Adj x y → y ∈ T:=by
 classical
 obtain⟨u,hu⟩:=hu
 let F:Set (Set V):={T | T ⊆ U ∧ (G.induce T).Connected}
 have hf:F.Nonempty:=⟨{u},Set.singleton_subset_iff.mpr hu,sC G u⟩
 obtain⟨T,ht,hm⟩:=Set.exists_max_image F Set.ncard F.toFinite hf
 refine⟨T,ht.1,ht.2,?_⟩
 intro x hx y hy hxy
 by_contra hn
 have hw:T∪{y} ∈ F:=⟨Set.union_subset ht.1 (Set.singleton_subset_iff.mpr hy),
  connected_induce_union ht.2.preconnected (sC G y).preconnected hx rfl hxy⟩
 exact (Set.ncard_lt_ncard (show T ⊂ T∪{y} from
  ⟨Set.subset_union_left,fun e=>hn (e (Or.inr rfl))⟩)).not_ge (hm _ hw)
omit [Fintype V] in
lemma sX {H0 T:Set V} {c:V}
  (h0:(G.induce H0).Connected) (hcH:c ∈ H0) (h4:T ⊆ H0 \ {c})
  (h2 : ∀ x ∈ T,∀ y ∈ H0 \ {c},G.Adj x y → y ∈ T) :
  (G.induce (H0 \ T)).Connected:=by
 have h3:c ∉ T:=fun h=>(h4 h).2 rfl
 have hc:c ∈ H0 \ T:=⟨hcH,h3⟩
 have h7 : ∀ (a b:H0),(G.induce H0).Walk a b →
   ∀ (ha:a.1 ∉ T),b.1=c →
    (G.induce (H0 \ T)).Reachable ⟨a.1,⟨a.2,ha⟩⟩ ⟨c,hc⟩:=by
  intro a b p
  induction p with
  | @nil u =>
   intro ha hbc
   have heq:(⟨u.1,⟨u.2,ha⟩⟩:(H0 \ T:Set V))=⟨c,hc⟩:=Subtype.ext hbc
   rw[heq]
  | @cons x y z hadj q ih =>
   intro hx hzc
   by_cases hxc:x.1=c
   ·
    have heq:(⟨x.1,⟨x.2,hx⟩⟩:(H0 \ T:Set V))=⟨c,hc⟩:=Subtype.ext hxc
    rw[heq]
   ·
    have h5:y.1 ∉ T:=by
     intro hyT
     exact hx (h2 y.1 hyT x.1 ⟨x.2,hxc⟩ (show G.Adj x.1 y.1 from hadj).symm)
    have h6:(G.induce (H0 \ T)).Adj ⟨x.1,⟨x.2,hx⟩⟩ ⟨y.1,⟨y.2,h5⟩⟩:=hadj
    exact h6.reachable.trans (ih h5 hzc)
 rw[SimpleGraph.connected_iff]
 refine⟨fun u w => ?_,⟨⟨c,hc⟩⟩⟩
 obtain⟨pu⟩:=h0.preconnected ⟨u.1,u.2.1⟩ ⟨c,hcH⟩
 obtain⟨pw⟩:=h0.preconnected ⟨w.1,w.2.1⟩ ⟨c,hcH⟩
 exact (h7 _ _ pu u.2.2 rfl).trans (h7 _ _ pw w.2.2 rfl).symm
omit [Fintype V] in
lemma rM {S T:Set V} (hST:S ⊆ T) {a b:S}
  (hr:(G.induce S).Reachable a b) :
  (G.induce T).Reachable ⟨a.1,hST a.2⟩ ⟨b.1,hST b.2⟩:=by
 obtain⟨p⟩:=hr
 induction p with
 | nil=>exact Reachable.refl _
 | @cons x y z hadj q ih =>
  have h6:(G.induce T).Adj ⟨x.1,hST x.2⟩ ⟨y.1,hST y.2⟩:=hadj
  exact h6.reachable.trans ih
def IP (H0 C:Set V):Prop :=
 C ⊆ H0 ∧ C.Nonempty ∧
  ∃ c ∈ H0 \ C,(G.induce (H0 \ C)).Connected ∧
   ∀ x ∈ C,∀ y ∈ H0 \ C,G.Adj x y → y=c
lemma cP {H0:Set V}
  (h0:(G.induce H0).Connected) (h1:2 ≤ H0.ncard)
  {c:V} (hc:c ∈ H0) (hnot : ¬ (G.induce (H0 \ {c})).Connected) :
  ∃ C1 C2,Disjoint C1 C2 ∧ IP G H0 C1 ∧ IP G H0 C2:=by
 have hne:(H0 \ {c}).Nonempty:=by
  by_contra h8
  rw[Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at h8
  have hle:H0.ncard ≤ ({c}:Set V).ncard:=Set.ncard_le_ncard h8
  rw[Set.ncard_singleton] at hle
  omega
 obtain⟨C1,c1,c2,c3⟩:=cI G hne
 have h9:((H0 \ {c}) \ C1).Nonempty:=by
  by_contra h8
  rw[Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at h8
  have heq:C1=H0 \ {c}:=Set.Subset.antisymm c1 h8
  rw[heq] at c2
  exact hnot c2
 obtain⟨C2,c4,c5,c6⟩:=cI G h9
 have hD:Disjoint C1 C2 :=
  Set.disjoint_left.mpr (fun x hx1z hx2z=>(c4 hx2z).2 hx1z)
 have c7:C2 ⊆ H0 \ {c}:=fun x hx=>(c4 hx).1
 have c8 : ∀ x ∈ C2,∀ y ∈ H0 \ {c},G.Adj x y → y ∈ C2:=by
  intro x hx y hy hxy
  have c9:y ∉ C1:=fun hy1z =>
   (c4 hx).2 (c3 y hy1z x (c7 hx) hxy.symm)
  exact c6 x hx y ⟨hy,c9⟩ hxy
 have mP : ∀ (C:Set V),C ⊆ H0 \ {c} → (G.induce C).Connected →
   (∀ x ∈ C,∀ y ∈ H0 \ {c},G.Adj x y → y ∈ C) → IP G H0 C:=by
  intro C hsub hcc hcl
  refine⟨fun x hx=>(hsub hx).1,Set.nonempty_coe_sort.mp hcc.nonempty,
   c,⟨hc,fun h=>(hsub h).2 rfl⟩,
   sX G h0 hc hsub hcl,?_⟩
  intro x hx y hy hxy
  by_contra hyc
  exact hy.2 (hcl x hx y ⟨hy.1,hyc⟩ hxy)
 exact⟨C1,C2,hD,
  mP C1 c1 c2 c3,
  mP C2 c7 c5 c8⟩
lemma mN {H0 C0:Set V}
  (h0:(G.induce H0).Connected) (hp0:IP G H0 C0) :
  ∃ C ⊆ C0,IP G H0 C ∧
   ∀ u ∈ C,(G.induce (H0 \ {u})).Connected:=by
 classical
 let F:Set (Set V):={C | C ⊆ C0 ∧ IP G H0 C}
 have hf:F.Nonempty:=⟨C0,Set.Subset.rfl,hp0⟩
 obtain⟨C,⟨hCC0,hpC⟩,hmin⟩:=Set.exists_min_image F Set.ncard F.toFinite hf
 refine⟨C,hCC0,hpC,?_⟩
 intro u huC
 by_contra hnotu
 rcases hpC with ⟨hCH0,_,c,hc,d0,_⟩
 have huH0:u ∈ H0:=hCH0 huC
 have huc:u≠c:=fun h=>hc.2 (h ▸ huC)
 let U:Set V:=H0 \ {u}
 let Fc:Set (Set V):={T | T ⊆ U ∧ c ∈ T ∧ (G.induce T).Connected}
 have hFc:Fc.Nonempty:=⟨{c},Set.singleton_subset_iff.mpr ⟨hc.1,huc.symm⟩,
  rfl,sC G c⟩
 obtain⟨Tc,⟨hTcU,hcTc,d3⟩,d4⟩ :=
  Set.exists_max_image Fc Set.ncard Fc.toFinite hFc
 have d1 : ∀ x ∈ Tc,∀ y ∈ U,G.Adj x y → y ∈ Tc:=by
  intro x hx y hy hxy
  by_contra hn
  have hw:Tc∪{y} ∈ Fc:=⟨Set.union_subset hTcU (Set.singleton_subset_iff.mpr hy),
   Or.inl hcTc,
   connected_induce_union d3.preconnected (sC G y).preconnected hx rfl hxy⟩
  exact (Set.ncard_lt_ncard (show Tc ⊂ Tc∪{y} from
   ⟨Set.subset_union_left,fun e=>hn (e (Or.inr rfl))⟩)).not_ge (d4 _ hw)
 have d2:H0 \ C ⊆ Tc:=by
  have hsubU:H0 \ C ⊆ U:=fun x hx=>⟨hx.1,fun h=>hx.2 ((Set.mem_singleton_iff.mp h) ▸ huC)⟩
  have hU:Tc∪(H0 \ C) ∈ Fc:=by
   refine⟨Set.union_subset hTcU hsubU,Or.inl hcTc,?_⟩
   rw[SimpleGraph.connected_iff]
   refine⟨fun a b => ?_,⟨⟨c,Or.inl hcTc⟩⟩⟩
   have to_c : ∀ z:(Tc∪(H0 \ C):Set V),
     (G.induce (Tc∪(H0 \ C))).Reachable z ⟨c,Or.inl hcTc⟩:=by
    intro z
    rcases z.2 with hzTc | d5
    ·
     exact rM G Set.subset_union_left
      (d3.preconnected ⟨z.1,hzTc⟩ ⟨c,hcTc⟩)
    ·
     have hr:=rM G (T:=Tc∪(H0 \ C)) Set.subset_union_right
      (d0.preconnected ⟨z.1,d5⟩ ⟨c,hc⟩)
     convert hr using 1
   exact (to_c a).trans (to_c b).symm
  intro x hx
  by_contra hxnot
  exact (Set.ncard_lt_ncard (show Tc ⊂ Tc∪(H0 \ C) from
   ⟨Set.subset_union_left,fun e=>hxnot (e (Or.inr hx))⟩)).not_ge (d4 _ hU)
 have hrem:(U \ Tc).Nonempty:=by
  by_contra h8
  rw[Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at h8
  have heq:Tc=U:=Set.Subset.antisymm hTcU h8
  rw[heq] at d3
  exact hnotu d3
 obtain⟨D,e0,d9,d8⟩:=cI G hrem
 have hDC:D ⊆ C \ {u}:=by
  intro x hx
  have hxU:x ∈ U:=(e0 hx).1
  have d6:x ∉ Tc:=(e0 hx).2
  have hxC:x ∈ C:=by
   by_contra d7
   exact d6 (d2 ⟨hxU.1,d7⟩)
  exact⟨hxC,hxU.2⟩
 have e1:D ⊆ H0 \ {u}:=fun x hx=>(e0 hx).1
 have e2 : ∀ x ∈ D,∀ y ∈ H0 \ {u},G.Adj x y → y ∈ D:=by
  intro x hx y hy hxy
  have e3:y ∉ Tc:=fun hyTc =>
   (e0 hx).2 (d1 y hyTc x (e1 hx) hxy.symm)
  exact d8 x hx y ⟨hy,e3⟩ hxy
 have hpD:IP G H0 D:=by
  refine⟨fun x hx=>(e1 hx).1,Set.nonempty_coe_sort.mp d9.nonempty,
   u,⟨huH0,fun h=>(hDC h).2 rfl⟩,
   sX G h0 huH0 e1 e2,?_⟩
  intro x hx y hy hxy
  by_contra hyu
  exact hy.2 (e2 x hx y ⟨hy.1,hyu⟩ hxy)
 have hDF:D ∈ F:=⟨fun x hx=>hCC0 (hDC hx).1,hpD⟩
 have e4:D ⊂ C:=⟨fun x hx=>(hDC hx).1,fun e=>(hDC (e huC)).2 rfl⟩
 exact (Set.ncard_lt_ncard e4).not_ge (hmin D hDF)
lemma tN {H0:Set V}
  (h0:(G.induce H0).Connected) (h1:2 ≤ H0.ncard) :
  ∃ u1 ∈ H0,∃ u2 ∈ H0,u1≠u2 ∧
   (G.induce (H0 \ {u1})).Connected ∧ (G.induce (H0 \ {u2})).Connected:=by
 classical
 by_cases hcut : ∃ c ∈ H0,¬ (G.induce (H0 \ {c})).Connected
 ·
  obtain⟨c,hc,hnot⟩:=hcut
  obtain⟨C10,C20,e7,hp10,hp20⟩:=cP G h0 h1 hc hnot
  obtain⟨C1,c1,hp1,hnc1⟩:=mN G h0 hp10
  obtain⟨C2,c4,hp2,hnc2⟩:=mN G h0 hp20
  have e8:Disjoint C1 C2:=e7.mono c1 c4
  obtain⟨u1,hu1⟩:=hp1.2.1
  obtain⟨u2,hu2⟩:=hp2.2.1
  exact⟨u1,hp1.1 hu1,u2,hp2.1 hu2,
   fun h=>Set.disjoint_left.mp e8 hu1 (h ▸ hu2),
   hnc1 u1 hu1,hnc2 u2 hu2⟩
 ·
  have hcut' : ∀ c ∈ H0,(G.induce (H0 \ {c})).Connected:=by
   intro c hc
   by_contra hnc
   exact hcut ⟨c,hc,hnc⟩
  obtain⟨u1,hu1⟩:=Set.nonempty_coe_sort.mp h0.nonempty
  have hne2:(H0 \ {u1}).Nonempty:=by
   by_contra h8
   rw[Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at h8
   have hle:=Set.ncard_le_ncard h8
   rw[Set.ncard_singleton] at hle
   omega
  obtain⟨u2,hu2,hne⟩:=hne2
  exact⟨u1,hu1,u2,hu2,Ne.symm hne,hcut' u1 hu1,hcut' u2 hu2⟩
lemma eA {k : ℕ} (hk:IsKVertexConnected G k)
  (X:Finset V) (hX:X.card < k) (P:Set V)
  (hPne:(P \ (X:Set V)).Nonempty)
  (hQne:((P∪(X:Set V))ᶜ).Nonempty) :
  ∃ x ∈ P \ (X:Set V),∃ y ∈ (P∪(X:Set V))ᶜ,G.Adj x y:=by
 obtain⟨a,haP,haX⟩:=hPne
 obtain⟨b,hb⟩:=hQne
 have hbP:b ∉ P:=fun h=>hb (Or.inl h)
 have hbX:b ∉ (X:Set V):=fun h=>hb (Or.inr h)
 have h0:=hk.2 X hX
 obtain⟨p⟩:=h0.preconnected ⟨a,haX⟩ ⟨b,hbX⟩
 have wS : ∀ (u w:((X:Set V)ᶜ : Set V)),
   (G.induce ((X:Set V)ᶜ)).Walk u w →
   u.1 ∈ P → w.1 ∉ P →
   ∃ x ∈ P \ (X:Set V),∃ y ∈ (P∪(X:Set V))ᶜ,G.Adj x y:=by
  intro u w q
  induction q with
  | nil=>intro hu hw;exact absurd hu hw
  | @cons x y z hadj r ih =>
   intro hx hz
   by_cases hy:y.1 ∈ P
   · exact ih hy hz
   · exact⟨x.1,⟨hx,x.2⟩,y.1,fun h=>h.elim hy y.2,hadj⟩
 exact wS _ _ p haP hbP
lemma tA (hk:IsKVertexConnected G 5)
  {H0 F:Set V} (h0:(G.induce H0).Connected) (h1:2 ≤ H0.ncard)
  (e5:Disjoint H0 F) (e6:F.ncard ≤ 3)
  (hout:((H0∪F)ᶜ).Nonempty) :
  ∃ u1 ∈ H0,∃ u2 ∈ H0,u1≠u2 ∧
   (G.induce (H0 \ {u1})).Connected ∧
   (G.induce (H0 \ {u2})).Connected ∧
   Hi G u1 ((H0∪F)ᶜ) ∧
   Hi G u2 ((H0∪F)ᶜ):=by
 classical
 by_cases hcut : ∃ c ∈ H0,¬ (G.induce (H0 \ {c})).Connected
 ·
  obtain⟨c,hc,hnot⟩:=hcut
  obtain⟨C10,C20,e7,hp10,hp20⟩:=cP G h0 h1 hc hnot
  obtain⟨C1,c1,hp1,hnc1⟩:=mN G h0 hp10
  obtain⟨C2,c4,hp2,hnc2⟩:=mN G h0 hp20
  have e8:Disjoint C1 C2:=e7.mono c1 c4
  have hP : ∀ C,IP G H0 C →
    ∃ u ∈ C,Hi G u ((H0∪F)ᶜ):=by
   intro C ⟨hCH0,hCne,c',hc',_,e9⟩
   let X:Finset V:=(F∪{c'}).toFinite.toFinset
   have x2:(X:Set V)=F∪{c'}:=Set.Finite.coe_toFinset _
   have x1:X.card < 5:=by
    rw[← Set.ncard_coe_finset,x2]
    have:=Set.ncard_union_le F {c'}
    rw[Set.ncard_singleton] at this
    omega
   have hCX:C \ (X:Set V)=C:=by
    ext x
    simp only[Set.mem_sdiff,x2,Set.mem_union,Set.mem_singleton_iff,not_or,
     and_iff_left_iff_imp]
    intro hxC
    exact⟨Set.disjoint_left.mp e5 (hCH0 hxC),fun h=>hc'.2 (h ▸ hxC)⟩
   have hCne' : (C \ (X:Set V)).Nonempty:=by rwa[hCX]
   have hout' : ((C∪(X:Set V))ᶜ).Nonempty:=by
    refine hout.mono ?_
    rw[Set.compl_subset_compl,x2]
    intro x hx
    rcases hx with hxC | hxF | rfl
    · exact Or.inl (hCH0 hxC)
    · exact Or.inr hxF
    · exact Or.inl hc'.1
   obtain⟨u,huCX,y,hy,huy⟩:=eA G hk X x1 C hCne' hout'
   rw[hCX] at huCX
   have x3:y ∉ H0:=by
    intro hyH0
    have x4:y ∉ C:=fun h=>hy (Or.inl h)
    have hyc' : y=c' := e9 u huCX y ⟨hyH0,x4⟩ huy
    exact hy (Or.inr (by rw[x2];exact Or.inr hyc'))
   have x5:y ∉ F:=fun h=>hy (Or.inr (by rw[x2];exact Or.inl h))
   exact⟨u,huCX,y,fun h=>h.elim x3 x5,huy⟩
  obtain⟨u1,hu1C1,x6⟩:=hP C1 hp1
  obtain⟨u2,hu2C2,x7⟩:=hP C2 hp2
  exact⟨u1,hp1.1 hu1C1,u2,hp2.1 hu2C2,
   fun h=>Set.disjoint_left.mp e8 hu1C1 (h ▸ hu2C2),
   hnc1 u1 hu1C1,hnc2 u2 hu2C2,x6,x7⟩
 ·
  have hcut' : ∀ c ∈ H0,(G.induce (H0 \ {c})).Connected :=
   fun c hc=>Classical.not_not.mp (fun hnc=>hcut ⟨c,hc,hnc⟩)
  have fO : ∀ (W:Set V),W ⊆ H0 → W.ncard ≤ 1 →
    ∃ u ∈ H0 \ W,Hi G u ((H0∪F)ᶜ):=by
   intro W hWH0 x8
   let X:Finset V:=(F∪W).toFinite.toFinset
   have x2:(X:Set V)=F∪W:=Set.Finite.coe_toFinset _
   have x1:X.card < 5:=by
    rw[← Set.ncard_coe_finset,x2]
    have:=Set.ncard_union_le F W
    omega
   have hH0X:H0 \ (X:Set V)=H0 \ W:=by
    ext x
    simp only[Set.mem_sdiff,x2,Set.mem_union,not_or]
    exact⟨fun ⟨h1,_,h3⟩=>⟨h1,h3⟩,
     fun ⟨h1,h2⟩=>⟨h1,Set.disjoint_left.mp e5 h1,h2⟩⟩
   have hne1:(H0 \ (X:Set V)).Nonempty:=by
    rw[hH0X]
    by_contra h8
    rw[Set.not_nonempty_iff_eq_empty,Set.sdiff_eq_empty] at h8
    have:=Set.ncard_le_ncard h8
    omega
   have hout' : ((H0∪(X:Set V))ᶜ).Nonempty:=by
    refine hout.mono ?_
    rw[Set.compl_subset_compl,x2]
    intro x hx
    rcases hx with hxH | hxF | hxW
    · exact Or.inl hxH
    · exact Or.inr hxF
    · exact Or.inl (hWH0 hxW)
   obtain⟨u,hu,y,hy,huy⟩:=eA G hk X x1 H0 hne1 hout'
   rw[hH0X] at hu
   refine⟨u,hu,y,?_,huy⟩
   intro x9
   rcases x9 with hyH | hyF
   · exact hy (Or.inl hyH)
   · exact hy (Or.inr (by rw[x2];exact Or.inl hyF))
  obtain⟨u1,hu1,x6⟩:=fO ∅ (Set.empty_subset _) (by simp)
  rw[Set.sdiff_empty] at hu1
  obtain⟨u2,hu2,x7⟩:=fO {u1} (Set.singleton_subset_iff.mpr hu1)
   (by simp)
  exact⟨u1,hu1,u2,hu2.1,fun h=>hu2.2 (h.symm),
   hcut' u1 hu1,hcut' u2 hu2.1,x6,x7⟩
lemma tF {i1 i2:Fin 3} (hne:i1≠i2) :
  ∃ i3:Fin 3,i3≠i1 ∧ i3≠i2 ∧ ∀ i:Fin 3,i=i1 ∨ i=i2 ∨ i=i3:=by
 fin_cases i1 <;> fin_cases i2 <;> first | exact absurd rfl hne | decide
lemma tP :
  ∀ (p1 p2 q1 q2:Fin 3),p1≠p2 → q1≠q2 →
   ∃ i:Fin 3,(i=p1 ∨ i=p2) ∧ (i=q1 ∨ i=q2):=by
 decide
omit [Fintype V] in
lemma eI {H0:Set V} {u:V}
  (h0:(G.induce H0).Connected) (hu:u ∈ H0) (hne:(H0 \ {u}).Nonempty) :
  Hi G u (H0 \ {u}):=by
 obtain⟨w,hwH,hwu⟩:=hne
 obtain⟨p⟩:=h0.preconnected ⟨u,hu⟩ ⟨w,hwH⟩
 cases p with
 | nil=>exact absurd (rfl:u ∈ ({u}:Set V)) hwu
 | @cons _ z _ hadj _ =>
  have hzu:z.1≠u:=(show G.Adj u z.1 from hadj).ne.symm
  exact⟨z.1,⟨z.2,hzu⟩,hadj⟩
lemma nP {S:Set V} (hc:(G.induce S).Connected):1 ≤ S.ncard:=by
 obtain⟨x,hx⟩:=Set.nonempty_coe_sort.mp hc.nonempty
 simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx)
structure KM (A B:Fin 3 → Set V):Prop where
 f0 : ∀ i1 i2,i1≠i2 → Disjoint (A i1) (A i2)
 f1 : ∀ j1 j2,j1≠j2 → Disjoint (B j1) (B j2)
 f2 : ∀ i j,Disjoint (A i) (B j)
 f3 : ∀ i,(G.induce (A i)).Connected
 f4 : ∀ j,(G.induce (B j)).Connected
 f5 : ∀ i j,Jo G (A i) (B j)
omit [Fintype V] in
lemma kM (hm:IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
  ∃ A B:Fin 3 → Set V,KM G A B:=by
 obtain⟨M,_,hD,h0,hL⟩:=hm
 refine⟨fun i=>M (Sum.inl i),fun j=>M (Sum.inr j),?_,?_,?_,?_,?_,?_⟩
 · intro i1 i2 hne;exact hD _ _ (fun h=>hne (Sum.inl.inj h))
 · intro j1 j2 hne;exact hD _ _ (fun h=>hne (Sum.inr.inj h))
 · intro i j;exact hD _ _ Sum.inl_ne_inr
 · intro i;exact h0 (Sum.inl i)
 · intro j;exact h0 (Sum.inr j)
 ·
  intro i j
  have hadj:(completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) :=
   Or.inl ⟨rfl,rfl⟩
  obtain⟨x,hx,y,hy,hxy⟩:=hL _ _ hadj
  exact⟨x,hx,y,hy,hxy⟩
omit [Fintype V] in
lemma kB {A B:Fin 3 → Set V} (M:KM G A B)
  (hA : ∃ i1 i2,i1≠i2 ∧ Jo G (A i1) (A i2))
  (hB : ∃ j1 j2,j1≠j2 ∧ Jo G (B j1) (B j2)) :
  IsMinor (⊤ : SimpleGraph (Fin 5)) G:=by
 obtain⟨i1,i2,hi12,hJA⟩:=hA
 obtain⟨j1,j2,hj12,hJB⟩:=hB
 obtain⟨i3,hi31,hi32,_⟩:=tF hi12
 obtain⟨j3,hj31,hj32,_⟩:=tF hj12
 let C:Set V:=A i3∪B j3
 have g1:(G.induce C).Connected:=by
  obtain⟨x,hx,y,hy,hxy⟩:=M.f5 i3 j3
  exact connected_induce_union (M.f3 i3).preconnected (M.f4 j3).preconnected hx hy hxy
 let F:Fin 5 → Set V := ![A i1,A i2,B j1,B j2,C]
 have g0 : ∀ k:Fin 5,(G.induce (F k)).Connected:=by
  intro k
  fin_cases k
  · exact M.f3 i1
  · exact M.f3 i2
  · exact M.f4 j1
  · exact M.f4 j2
  · exact g1
 refine⟨F,fun k=>Set.nonempty_coe_sort.mp (g0 k).nonempty,?_,g0,?_⟩
 ·
  intro p q hpq
  have g2:Disjoint (A i1) C :=
   Set.disjoint_union_right.mpr ⟨M.f0 i1 i3 hi31.symm,M.f2 i1 j3⟩
  have g3:Disjoint (A i2) C :=
   Set.disjoint_union_right.mpr ⟨M.f0 i2 i3 hi32.symm,M.f2 i2 j3⟩
  have g4:Disjoint (B j1) C :=
   Set.disjoint_union_right.mpr ⟨(M.f2 i3 j1).symm,M.f1 j1 j3 hj31.symm⟩
  have g5:Disjoint (B j2) C :=
   Set.disjoint_union_right.mpr ⟨(M.f2 i3 j2).symm,M.f1 j2 j3 hj32.symm⟩
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact M.f0 i1 i2 hi12
  · exact M.f2 i1 j1
  · exact M.f2 i1 j2
  · exact g2
  · exact M.f0 i2 i1 hi12.symm
  · exact absurd rfl hpq
  · exact M.f2 i2 j1
  · exact M.f2 i2 j2
  · exact g3
  · exact (M.f2 i1 j1).symm
  · exact (M.f2 i2 j1).symm
  · exact absurd rfl hpq
  · exact M.f1 j1 j2 hj12
  · exact g4
  · exact (M.f2 i1 j2).symm
  · exact (M.f2 i2 j2).symm
  · exact M.f1 j2 j1 hj12.symm
  · exact absurd rfl hpq
  · exact g5
  · exact g2.symm
  · exact g3.symm
  · exact g4.symm
  · exact g5.symm
  · exact absurd rfl hpq
 ·
  intro p q hpq
  have hne:p≠q:=(SimpleGraph.top_adj p q).mp hpq
  change Jo G (F p) (F q)
  have g6:Jo G (A i1) C:=jM G Set.Subset.rfl Set.subset_union_right (M.f5 i1 j3)
  have g7:Jo G (A i2) C:=jM G Set.Subset.rfl Set.subset_union_right (M.f5 i2 j3)
  have g8:Jo G (B j1) C :=
   jM G Set.Subset.rfl Set.subset_union_left (jS G (M.f5 i3 j1))
  have g9:Jo G (B j2) C :=
   jM G Set.Subset.rfl Set.subset_union_left (jS G (M.f5 i3 j2))
  fin_cases p <;> fin_cases q
  · exact absurd rfl hne
  · exact hJA
  · exact M.f5 i1 j1
  · exact M.f5 i1 j2
  · exact g6
  · exact jS G hJA
  · exact absurd rfl hne
  · exact M.f5 i2 j1
  · exact M.f5 i2 j2
  · exact g7
  · exact jS G (M.f5 i1 j1)
  · exact jS G (M.f5 i2 j1)
  · exact absurd rfl hne
  · exact hJB
  · exact g8
  · exact jS G (M.f5 i1 j2)
  · exact jS G (M.f5 i2 j2)
  · exact jS G hJB
  · exact absurd rfl hne
  · exact g9
  · exact jS G g6
  · exact jS G g7
  · exact jS G g8
  · exact jS G g9
  · exact absurd rfl hne
def AM (H0:Set V) (u:V) (A:Fin 3 → Set V):Prop :=
 ∃ i0:Fin 3,∀ i:Fin 3,i≠i0 → Jo G (H0 \ {u}) (A i)
omit [Fintype V] in
lemma nA {H0:Set V} {u:V} {A:Fin 3 → Set V}
  (hn : ¬ AM G H0 u A) :
  ∃ p1 p2:Fin 3,p1≠p2 ∧
   ¬ Jo G (H0 \ {u}) (A p1) ∧ ¬ Jo G (H0 \ {u}) (A p2):=by
 by_cases h0:Jo G (H0 \ {u}) (A 0)
 ·
  by_cases h1:Jo G (H0 \ {u}) (A 1)
  ·
   exfalso;apply hn;refine⟨2,fun i hi => ?_⟩
   fin_cases i
   · exact h0
   · exact h1
   · exact absurd rfl hi
  ·
   by_cases h2:Jo G (H0 \ {u}) (A 2)
   ·
    exfalso;apply hn;refine⟨1,fun i hi => ?_⟩
    fin_cases i
    · exact h0
    · exact absurd rfl hi
    · exact h2
   · exact⟨1,2,by decide,h1,h2⟩
 ·
  by_cases h1:Jo G (H0 \ {u}) (A 1)
  ·
   by_cases h2:Jo G (H0 \ {u}) (A 2)
   ·
    exfalso;apply hn;refine⟨0,fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h1
    · exact h2
   · exact⟨0,2,by decide,h0,h2⟩
  · exact⟨0,1,by decide,h0,h1⟩
omit [Fintype V] in
lemma hU {H0 T:Set V} {u:V}
  (hj:Jo G H0 T) (hnj : ¬ Jo G (H0 \ {u}) T) :
  Hi G u T:=by
 obtain⟨x,hxH,hhit⟩:=hj
 by_cases hxu:x=u
 · exact hxu ▸ hhit
 · exact absurd ⟨x,⟨hxH,hxu⟩,hhit⟩ hnj
omit [Fintype V] in
lemma aM {H0:Set V} {u1 u2:V} {A:Fin 3 → Set V}
  (hne:u1≠u2) (hjoin : ∀ i:Fin 3,Jo G H0 (A i)) :
  AM G H0 u1 A ∨ AM G H0 u2 A:=by
 by_contra hnor
 rw[not_or] at hnor
 obtain⟨p1,p2,hp,hnp1,hnp2⟩:=nA G hnor.1
 obtain⟨q1,q2,hq,hnq1,hnq2⟩:=nA G hnor.2
 obtain⟨i,hip,hiq⟩:=tP p1 p2 q1 q2 hp hq
 have hn1 : ¬ Jo G (H0 \ {u1}) (A i):=by rcases hip with rfl | rfl <;> assumption
 have hn2 : ¬ Jo G (H0 \ {u2}) (A i):=by rcases hiq with rfl | rfl <;> assumption
 obtain⟨x,hxH,hhit⟩:=hjoin i
 have hx1:x=u1:=by
  by_contra h1;exact hn1 ⟨x,⟨hxH,h1⟩,hhit⟩
 have hx2:x=u2:=by
  by_contra h2;exact hn2 ⟨x,⟨hxH,h2⟩,hhit⟩
 exact hne (hx1.symm.trans hx2)
lemma eS (hm : ∃ A B,KM G A B) :
  ∃ A B:Fin 3 → Set V,KM G A B ∧ ∀ i:Fin 3,(A i).ncard=1:=by
 classical
 let F:Set ((Fin 3 → Set V) × (Fin 3 → Set V)):={p | KM G p.1 p.2}
 have hFne:F.Nonempty:=by
  obtain⟨A,B,hM⟩:=hm;exact⟨⟨A,B⟩,hM⟩
 let cS:(Fin 3 → Set V) × (Fin 3 → Set V) → ℕ := fun p =>
  5 * ((p.1 0).ncard+(p.1 1).ncard+(p.1 2).ncard) +
  4 * ((p.2 0).ncard+(p.2 1).ncard+(p.2 2).ncard)
 obtain⟨⟨A,B⟩,hM,hmin⟩:=Set.exists_min_image F cS F.toFinite hFne
 change KM G A B at hM
 refine⟨A,B,hM,?_⟩
 intro i0
 have hpos:1 ≤ (A i0).ncard:=nP G (hM.f3 i0)
 by_contra hne1
 have hge2:2 ≤ (A i0).ncard:=by omega
 obtain⟨u1,hu1,u2,hu2,hne12,hnc1,hnc2⟩:=tN G (hM.f3 i0) hge2
 have hI:=aM G hne12 (fun j=>hM.f5 i0 j)
 have sS : ∀ u ∈ A i0,(G.induce (A i0 \ {u})).Connected →
   AM G (A i0) u B → False:=by
  intro u hu hnc ⟨j0,hj0z⟩
  have h9:(A i0 \ {u}).Nonempty:=Set.nonempty_coe_sort.mp hnc.nonempty
  have k1:(A i0 \ {u}).ncard+1=(A i0).ncard :=
   Set.ncard_sdiff_singleton_add_one hu
  by_cases hj0:Jo G (A i0 \ {u}) (B j0)
  ·
   let A' : Fin 3 → Set V:=fun i=>if i=i0 then A i0 \ {u} else A i
   have hM' : KM G A' B:=by
    refine⟨?_,hM.f1,?_,?_,hM.f4,?_⟩
    ·
     intro i1 i2 hi
     dsimp only[A']
     split_ifs with h1 h2 h2
     · exact absurd (h1.trans h2.symm) hi
     · subst h1;exact (hM.f0 i1 i2 hi).mono_left Set.sdiff_subset
     · subst h2;exact (hM.f0 i1 i2 hi).mono_right Set.sdiff_subset
     · exact hM.f0 i1 i2 hi
    ·
     intro i j;dsimp only[A']
     split_ifs with hi
     · subst hi;exact (hM.f2 i j).mono_left Set.sdiff_subset
     · exact hM.f2 i j
    ·
     intro i;dsimp only[A']
     by_cases hi:i=i0
     · rw[if_pos hi];exact hnc
     · rw[if_neg hi];exact hM.f3 i
    ·
     intro i j;dsimp only[A']
     split_ifs with hi
     ·
      by_cases hj:j=j0
      · exact hj ▸ hj0
      · exact hj0z j hj
     · exact hM.f5 i j
   have hlt:cS ⟨A',B⟩ < cS ⟨A,B⟩:=by
    have hi0:i0=0 ∨ i0=1 ∨ i0=2:=by fin_cases i0 <;> simp
    rcases hi0 with rfl | rfl | rfl <;> dsimp only[cS,A'] <;>
     simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] <;> omega
   exact hlt.not_ge (hmin ⟨A',B⟩ hM')
  ·
   have k3:Hi G u (B j0):=hU G (hM.f5 i0 j0) hj0
   have k4:Hi G u (A i0 \ {u}):=eI G (hM.f3 i0) hu h9
   have k5:u ∉ B j0:=Set.disjoint_left.mp (hM.f2 i0 j0) hu
   have k2:(B j0∪{u}).ncard=(B j0).ncard+1:=by
    rw[Set.union_comm,← Set.insert_eq,Set.ncard_insert_of_notMem k5]
   let A' : Fin 3 → Set V:=fun i=>if i=i0 then A i0 \ {u} else A i
   let B' : Fin 3 → Set V:=fun j=>if j=j0 then B j0∪{u} else B j
   have k6:(G.induce (B j0∪{u})).Connected:=by
    obtain⟨y,hy,huy⟩:=k3
    exact connected_induce_union (hM.f4 j0).preconnected (sC G u).preconnected
     hy rfl huy.symm
   have hM' : KM G A' B' := by
    refine⟨?_,?_,?_,?_,?_,?_⟩
    ·
     intro i1 i2 hi;dsimp only[A']
     split_ifs with h1 h2 h2
     · exact absurd (h1.trans h2.symm) hi
     · subst h1;exact (hM.f0 i1 i2 hi).mono_left Set.sdiff_subset
     · subst h2;exact (hM.f0 i1 i2 hi).mono_right Set.sdiff_subset
     · exact hM.f0 i1 i2 hi
    ·
     intro j1 j2 hj;dsimp only[B']
     split_ifs with h1 h2 h2
     · exact absurd (h1.trans h2.symm) hj
     ·
      subst h1
      exact Set.disjoint_union_left.mpr ⟨hM.f1 j1 j2 hj,
       Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hM.f2 i0 j2) hu)⟩
     ·
      subst h2
      exact Set.disjoint_union_right.mpr ⟨hM.f1 j1 j2 hj,
       Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.f2 i0 j1) hu)⟩
     · exact hM.f1 j1 j2 hj
    ·
     intro i j;dsimp only[A',B']
     split_ifs with hi hj hj
     ·
      exact Set.disjoint_union_right.mpr ⟨(hM.f2 i0 j0).mono_left Set.sdiff_subset,
       Set.disjoint_singleton_right.mpr (fun h=>h.2 rfl)⟩
     · exact (hM.f2 i0 j).mono_left Set.sdiff_subset
     ·
      exact Set.disjoint_union_right.mpr ⟨hM.f2 i j0,
       Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.f0 i0 i (Ne.symm hi)) hu)⟩
     · exact hM.f2 i j
    ·
     intro i;dsimp only[A']
     by_cases hi:i=i0
     · rw[if_pos hi];exact hnc
     · rw[if_neg hi];exact hM.f3 i
    ·
     intro j;dsimp only[B']
     by_cases hj:j=j0
     · rw[if_pos hj];exact k6
     · rw[if_neg hj];exact hM.f4 j
    ·
     intro i j;dsimp only[A',B']
     split_ifs with hi hj hj
     ·
      obtain⟨z,hz,huz⟩:=k4
      exact⟨z,hz,u,Or.inr rfl,huz.symm⟩
     · exact hj0z j hj
     · exact jM G Set.Subset.rfl Set.subset_union_left (hM.f5 i j0)
     · exact hM.f5 i j
   have hlt:cS ⟨A',B'⟩ < cS ⟨A,B⟩:=by
    have hi0:i0=0 ∨ i0=1 ∨ i0=2:=by fin_cases i0 <;> simp
    have hj0' : j0=0 ∨ j0=1 ∨ j0=2:=by fin_cases j0 <;> simp
    rcases hi0 with rfl | rfl | rfl <;> rcases hj0' with rfl | rfl | rfl <;>
     dsimp only[cS,A',B'] <;>
     simp only[↓reduceIte,Fin.isValue,Fin.reduceEq,k2] <;> omega
   exact hlt.not_ge (hmin ⟨A',B'⟩ hM')
 rcases hI with hm1z | hm2
 · exact sS u1 hu1 hnc1 hm1z
 · exact sS u2 hu2 hnc2 hm2
def VS (A B:Fin 3 → Set V):Prop :=
 KM G A B ∧
  (A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ ∧
  ∃ j1 j2:Fin 3,j1≠j2 ∧ Jo G (B j1) (B j2)
lemma eV (hk:IsKVertexConnected G 5) (hm : ∃ A B,KM G A B) :
  ∃ A B:Fin 3 → Set V,VS G A B:=by
 classical
 obtain⟨A,B0,hM0,hA1⟩:=eS G hm
 let F:Set (Fin 3 → Set V):={B | KM G A B}
 have hFne:F.Nonempty:=⟨B0,hM0⟩
 let bS:(Fin 3 → Set V) → ℕ := fun B=>(B 0).ncard+(B 1).ncard+(B 2).ncard
 obtain⟨B,hM,hmax⟩:=Set.exists_max_image F bS F.toFinite hFne
 change KM G A B at hM
 let U_A:Set V:=A 0∪A 1∪A 2
 let U_B:Set V:=B 0∪B 1∪B 2
 have k7:U_A.ncard ≤ 3:=by
  have h1:=Set.ncard_union_le (A 0∪A 1) (A 2)
  have h2:=Set.ncard_union_le (A 0) (A 1)
  have:=hA1 0;have:=hA1 1;have:=hA1 2
  dsimp only[U_A];omega
 let X:Finset V:=U_A.toFinite.toFinset
 have x2:(X:Set V)=U_A:=Set.Finite.coe_toFinset _
 have x1:X.card < 5:=by
  rw[← Set.ncard_coe_finset,x2];omega
 have k8:Disjoint U_A U_B:=by
  refine Set.disjoint_left.mpr (fun x hxA hxB => ?_)
  have hA_idx : ∃ i,x ∈ A i:=by
   rcases hxA with (h | h) | h
   · exact⟨0,h⟩
   · exact⟨1,h⟩
   · exact⟨2,h⟩
  have hB_idx : ∃ j,x ∈ B j:=by
   rcases hxB with (h | h) | h
   · exact⟨0,h⟩
   · exact⟨1,h⟩
   · exact⟨2,h⟩
  obtain⟨i,hi⟩:=hA_idx
  obtain⟨j,hj⟩:=hB_idx
  exact Set.disjoint_left.mp (hM.f2 i j) hi hj
 have hS:U_A∪U_B=Set.univ:=by
  by_contra k9
  have hout:((U_B∪(X:Set V))ᶜ).Nonempty:=by
   rw[x2,Set.union_comm]
   exact Set.nonempty_compl.mpr k9
  have hUBX:U_B \ (X:Set V)=U_B:=by
   rw[x2];exact Disjoint.sdiff_eq_left k8.symm
  have hUBne:(U_B \ (X:Set V)).Nonempty:=by
   rw[hUBX]
   obtain⟨z,hz⟩:=Set.nonempty_coe_sort.mp (hM.f4 0).nonempty
   exact⟨z,Or.inl (Or.inl hz)⟩
  obtain⟨x,hxUB,y,hy,hxy⟩ :=
   eA G hk X x1 U_B hUBne hout
  rw[hUBX] at hxUB
  have z1:y ∉ U_B:=fun h=>hy (Or.inl h)
  have z2:y ∉ U_A:=fun h=>hy (Or.inr (by rwa[x2]))
  have grow : ∀ j0:Fin 3,x ∈ B j0 → False:=by
   intro j0 hxj
   let B' : Fin 3 → Set V:=fun j=>if j=j0 then B j0∪{y} else B j
   have hunot:y ∉ B j0:=by
    intro h;apply z1;fin_cases j0
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
   have k2:(B j0∪{y}).ncard=(B j0).ncard+1:=by
    rw[Set.union_comm,← Set.insert_eq,Set.ncard_insert_of_notMem hunot]
   have hM' : KM G A B' := by
    refine⟨hM.f0,?_,?_,hM.f3,?_,?_⟩
    ·
     intro j1 j2 hj;dsimp only[B']
     split_ifs with h1 h2 h2
     · exact absurd (h1.trans h2.symm) hj
     ·
      subst h1
      refine Set.disjoint_union_left.mpr ⟨hM.f1 j1 j2 hj,Set.disjoint_singleton_left.mpr ?_⟩
      intro hy2;apply z1;fin_cases j2
      · exact Or.inl (Or.inl hy2)
      · exact Or.inl (Or.inr hy2)
      · exact Or.inr hy2
     ·
      subst h2
      refine Set.disjoint_union_right.mpr ⟨hM.f1 j1 j2 hj,Set.disjoint_singleton_right.mpr ?_⟩
      intro hy1;apply z1;fin_cases j1
      · exact Or.inl (Or.inl hy1)
      · exact Or.inl (Or.inr hy1)
      · exact Or.inr hy1
     · exact hM.f1 j1 j2 hj
    ·
     intro i j;dsimp only[B']
     split_ifs with hj
     ·
      refine Set.disjoint_union_right.mpr ⟨hM.f2 i j0,Set.disjoint_singleton_right.mpr ?_⟩
      intro hyi;apply z2;fin_cases i
      · exact Or.inl (Or.inl hyi)
      · exact Or.inl (Or.inr hyi)
      · exact Or.inr hyi
     · exact hM.f2 i j
    ·
     intro j;dsimp only[B']
     by_cases hj:j=j0
     ·
      rw[if_pos hj]
      exact connected_induce_union (hM.f4 j0).preconnected (sC G y).preconnected
       hxj rfl hxy
     · rw[if_neg hj];exact hM.f4 j
    ·
     intro i j;dsimp only[B']
     split_ifs
     · exact jM G Set.Subset.rfl Set.subset_union_left (hM.f5 i j0)
     · exact hM.f5 i j
   have hgt:bS B < bS B' := by
    have hj0' : j0=0 ∨ j0=1 ∨ j0=2:=by fin_cases j0 <;> simp
    rcases hj0' with rfl | rfl | rfl <;> dsimp only[bS,B'] <;>
     simp only[↓reduceIte,Fin.isValue,Fin.reduceEq,k2] <;> omega
   exact hgt.not_ge (hmax B' hM')
  rcases hxUB with (hx0 | hx1) | hx2
  · exact grow 0 hx0
  · exact grow 1 hx1
  · exact grow 2 hx2
 have z3:B 0 ⊆ U_B:=fun z hz=>Or.inl (Or.inl hz)
 have hB0X:B 0 \ (X:Set V)=B 0:=by
  rw[x2]
  exact Disjoint.sdiff_eq_left (k8.symm.mono_left z3)
 have hB0ne:(B 0 \ (X:Set V)).Nonempty:=by
  rw[hB0X];exact Set.nonempty_coe_sort.mp (hM.f4 0).nonempty
 have z4:((B 0∪(X:Set V))ᶜ).Nonempty:=by
  obtain⟨z,hz⟩:=Set.nonempty_coe_sort.mp (hM.f4 1).nonempty
  refine⟨z,?_⟩
  rw[x2]
  rintro (hz0 | hzUA)
  · exact Set.disjoint_left.mp (hM.f1 1 0 (by decide)) hz hz0
  · exact Set.disjoint_right.mp k8 (Or.inl (Or.inr hz)) hzUA
 obtain⟨x,hx0,y,hy,hxy⟩ :=
  eA G hk X x1 (B 0) hB0ne z4
 rw[hB0X] at hx0
 have hyUB:y ∈ U_B:=by
  have:y ∈ U_A∪U_B:=by rw[hS];trivial
  rcases this with hyUA | hyUB
  · exfalso;exact hy (Or.inr (by rwa[x2]))
  · exact hyUB
 have heB : ∃ j1 j2:Fin 3,j1≠j2 ∧ Jo G (B j1) (B j2):=by
  rcases hyUB with (hy0 | hy1) | hy2
  · exact absurd (Or.inl hy0) hy
  · exact⟨0,1,by decide,x,hx0,y,hy1,hxy⟩
  · exact⟨0,2,by decide,x,hx0,y,hy2,hxy⟩
 exact⟨A,B,hM,hS,heB⟩
omit [Fintype V] in
lemma mB {A B:Fin 3 → Set V}
  (hS:(A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ) (x:V) :
  (∃ i:Fin 3,x ∈ A i) ∨ (∃ j:Fin 3,x ∈ B j):=by
 have hx:x ∈ (A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2):=by rw[hS];trivial
 rcases hx with ((h | h) | h) | ((h | h) | h)
 · exact Or.inl ⟨0,h⟩
 · exact Or.inl ⟨1,h⟩
 · exact Or.inl ⟨2,h⟩
 · exact Or.inr ⟨0,h⟩
 · exact Or.inr ⟨1,h⟩
 · exact Or.inr ⟨2,h⟩
omit [Fintype V] in
lemma sF {A B:Fin 3 → Set V}
  (h : ∀ x:V,(∃ i:Fin 3,x ∈ A i) ∨ (∃ j:Fin 3,x ∈ B j)) :
  (A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ:=by
 ext x
 simp only[Set.mem_univ,iff_true]
 rcases h x with ⟨i,hi⟩ | ⟨j,hj⟩
 ·
  fin_cases i
  · exact Or.inl (Or.inl (Or.inl hi))
  · exact Or.inl (Or.inl (Or.inr hi))
  · exact Or.inl (Or.inr hi)
 ·
  fin_cases j
  · exact Or.inr (Or.inl (Or.inl hj))
  · exact Or.inr (Or.inl (Or.inr hj))
  · exact Or.inr (Or.inr hj)
omit [Fintype V] in
lemma vP {A B:Fin 3 → Set V} (hv:VS G A B) (σ : Equiv.Perm (Fin 3)) :
  VS G A (B ∘ σ):=by
 rcases hv with ⟨hM,hS,j1,j2,hj,hJ⟩
 refine⟨⟨hM.f0,?_,?_,hM.f3,?_,?_⟩,?_,?_⟩
 · intro p q hpq;exact hM.f1 (σ p) (σ q) (σ.injective.ne hpq)
 · intro i j;exact hM.f2 i (σ j)
 · intro j;exact hM.f4 (σ j)
 · intro i j;exact hM.f5 i (σ j)
 ·
  apply sF
  intro x
  rcases mB hS x with hA | ⟨j,hjB⟩
  · exact Or.inl hA
  · exact Or.inr ⟨σ.symm j,by simpa using hjB⟩
 · exact⟨σ.symm j1,σ.symm j2,σ.symm.injective.ne hj,by simpa using hJ⟩
lemma nF (hk:IsKVertexConnected G 5)
  {A B:Fin 3 → Set V} (hM:KM G A B)
  (hS:(A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ)
  (hnoA : ∀ i1 i2,i1≠i2 → ¬ Jo G (A i1) (A i2))
  (i0:Fin 3) (S:Set V) (hSB:S ⊆ B 0∪B 1∪B 2) (r1:S.ncard ≤ 4)
  (hnoJ : ∀ j:Fin 3,¬ Jo G (A i0) (B j \ S)):False:=by
 classical
 let X:Finset V:=S.toFinite.toFinset
 have x2:(X:Set V)=S:=Set.Finite.coe_toFinset _
 have x1:X.card < 5:=by rw[← Set.ncard_coe_finset,x2];omega
 have z5 : ∀ i:Fin 3,Disjoint (A i) S:=by
  intro i
  refine Set.disjoint_left.mpr (fun x hxA hxS => ?_)
  rcases hSB hxS with (h | h) | h
  · exact Set.disjoint_left.mp (hM.f2 i 0) hxA h
  · exact Set.disjoint_left.mp (hM.f2 i 1) hxA h
  · exact Set.disjoint_left.mp (hM.f2 i 2) hxA h
 have hAX:A i0 \ (X:Set V)=A i0:=by
  rw[x2];exact Disjoint.sdiff_eq_left (z5 i0)
 have hAne:(A i0 \ (X:Set V)).Nonempty:=by
  rw[hAX];exact Set.nonempty_coe_sort.mp (hM.f3 i0).nonempty
 let i1:Fin 3:=if i0=0 then 1 else 0
 have hi1:i1≠i0:=by fin_cases i0 <;> decide
 have hout:((A i0∪(X:Set V))ᶜ).Nonempty:=by
  obtain⟨z,hz⟩:=Set.nonempty_coe_sort.mp (hM.f3 i1).nonempty
  refine⟨z,?_⟩
  rw[x2]
  rintro (hza | hzs)
  · exact Set.disjoint_left.mp (hM.f0 i1 i0 hi1) hz hza
  · exact Set.disjoint_left.mp (z5 i1) hz hzs
 obtain⟨x,hxA,y,hy,hxy⟩ :=
  eA G hk X x1 (A i0) hAne hout
 rw[hAX] at hxA
 have z6:y ∉ A i0:=fun h=>hy (Or.inl h)
 have z7:y ∉ S:=fun h=>hy (Or.inr (by rwa[x2]))
 rcases mB hS y with ⟨i,hyAi⟩ | ⟨j,hyBj⟩
 ·
  have hii0:i0≠i:=fun h=>z6 (h ▸ hyAi)
  exact hnoA i0 i hii0 ⟨x,hxA,y,hyAi,hxy⟩
 · exact hnoJ j ⟨x,hxA,y,⟨hyBj,z7⟩,hxy⟩
lemma mA {A B:Fin 3 → Set V} (hM:KM G A B)
  (hS:(A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ)
  (j0 i0:Fin 3) {u:V} (hu:u ∈ B j0)
  (hnc:(G.induce (B j0 \ {u})).Connected)
  (k4:Hi G u (A i0))
  (hI : ∀ i:Fin 3,i≠i0 → Jo G (B j0 \ {u}) (A i)) :
  let A' : Fin 3 → Set V:=fun i=>if i=i0 then A i0∪{u} else A i
  let B' : Fin 3 → Set V:=fun j=>if j=j0 then B j0 \ {u} else B j
  KM G A' B' ∧
   (A' 0∪A' 1∪A' 2)∪(B' 0∪B' 1∪B' 2)=Set.univ ∧
   ((B' 0).ncard+(B' 1).ncard+(B' 2).ncard)+1 =
    (B 0).ncard+(B 1).ncard+(B 2).ncard:=by
 intro A' B'
 have h9:(B j0 \ {u}).Nonempty:=Set.nonempty_coe_sort.mp hnc.nonempty
 have k3:Hi G u (B j0 \ {u}):=eI G (hM.f4 j0) hu h9
 have z8:(G.induce (A i0∪{u})).Connected:=by
  obtain⟨x,hx,hux⟩:=k4
  exact connected_induce_union (hM.f3 i0).preconnected (sC G u).preconnected
   hx rfl hux.symm
 have k1:(B j0 \ {u}).ncard+1=(B j0).ncard :=
  Set.ncard_sdiff_singleton_add_one hu
 refine⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
 ·
  intro i1 i2 hi;dsimp only[A']
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hi
  ·
   subst h1
   exact Set.disjoint_union_left.mpr ⟨hM.f0 i1 i2 hi,
    Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp (hM.f2 i2 j0) hu)⟩
  ·
   subst h2
   exact Set.disjoint_union_right.mpr ⟨hM.f0 i1 i2 hi,
    Set.disjoint_singleton_right.mpr (Set.disjoint_right.mp (hM.f2 i1 j0) hu)⟩
  · exact hM.f0 i1 i2 hi
 ·
  intro j1 j2 hj;dsimp only[B']
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hj
  · subst h1;exact (hM.f1 j1 j2 hj).mono_left Set.sdiff_subset
  · subst h2;exact (hM.f1 j1 j2 hj).mono_right Set.sdiff_subset
  · exact hM.f1 j1 j2 hj
 ·
  intro i j;dsimp only[A',B']
  split_ifs with hi hj hj
  ·
   exact Set.disjoint_union_left.mpr ⟨(hM.f2 i0 j0).mono_right Set.sdiff_subset,
    Set.disjoint_singleton_left.mpr (fun h=>h.2 rfl)⟩
  ·
   exact Set.disjoint_union_left.mpr ⟨hM.f2 i0 j,
    Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hM.f1 j0 j (Ne.symm hj)) hu)⟩
  · exact (hM.f2 i j0).mono_right Set.sdiff_subset
  · exact hM.f2 i j
 ·
  intro i;dsimp only[A']
  by_cases hi:i=i0
  · rw[if_pos hi];exact z8
  · rw[if_neg hi];exact hM.f3 i
 ·
  intro j;dsimp only[B']
  by_cases hj:j=j0
  · rw[if_pos hj];exact hnc
  · rw[if_neg hj];exact hM.f4 j
 ·
  intro i j;dsimp only[A',B']
  split_ifs with hi hj hj
  ·
   obtain⟨z,hz,huz⟩:=k3
   exact⟨u,Or.inr rfl,z,hz,huz⟩
  · exact jM G Set.subset_union_left Set.Subset.rfl (hM.f5 i0 j)
  · exact jS G (hI i hi)
  · exact hM.f5 i j
 ·
  apply sF
  intro x
  by_cases hxu:x=u
  · subst hxu;exact Or.inl ⟨i0,by simp[A']⟩
  ·
   rcases mB hS x with ⟨i,hi⟩ | ⟨j,hj⟩
   ·
    refine Or.inl ⟨i,?_⟩
    dsimp only[A'];split_ifs with h
    · exact Or.inl (h ▸ hi)
    · exact hi
   ·
    refine Or.inr ⟨j,?_⟩
    dsimp only[B'];split_ifs with h
    · exact⟨h ▸ hj,hxu⟩
    · exact hj
 ·
  have hj0' : j0=0 ∨ j0=1 ∨ j0=2:=by fin_cases j0 <;> simp
  rcases hj0' with rfl | rfl | rfl <;> dsimp only[B'] <;>
   simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] <;> omega
lemma mV {A B:Fin 3 → Set V} (hM:KM G A B)
  (hS:(A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ)
  (j0 k0:Fin 3) (hjk:j0≠k0) {u:V} (hu:u ∈ B j0)
  (hnc:(G.induce (B j0 \ {u})).Connected)
  (k3:Hi G u (B k0))
  (hall : ∀ i:Fin 3,Jo G (B j0 \ {u}) (A i)) :
  let B' : Fin 3 → Set V :=
   fun j=>if j=j0 then B j0 \ {u} else if j=k0 then B k0∪{u} else B j
  VS G A B' ∧
   (∀ j,(B' j).ncard =
    if j=j0 then (B j0).ncard - 1 else if j=k0 then (B k0).ncard+1 else (B j).ncard) ∧
   2 ≤ (B j0).ncard:=by
 intro B'
 have h9:(B j0 \ {u}).Nonempty:=Set.nonempty_coe_sort.mp hnc.nonempty
 have z9:1 ≤ (B j0 \ {u}).ncard:=nP G hnc
 have k1:(B j0 \ {u}).ncard+1=(B j0).ncard :=
  Set.ncard_sdiff_singleton_add_one hu
 have y1:u ∉ B k0:=Set.disjoint_left.mp (hM.f1 j0 k0 hjk) hu
 have k2:(B k0∪{u}).ncard=(B k0).ncard+1:=by
  rw[Set.union_comm,← Set.insert_eq,Set.ncard_insert_of_notMem y1]
 have y2:Hi G u (B j0 \ {u}):=eI G (hM.f4 j0) hu h9
 have y3:(G.induce (B k0∪{u})).Connected:=by
  obtain⟨y,hy,huy⟩:=k3
  exact connected_induce_union (hM.f4 k0).preconnected (sC G u).preconnected
   hy rfl huy.symm
 refine⟨⟨⟨hM.f0,?_,?_,hM.f3,?_,?_⟩,?_,?_⟩,?_,by omega⟩
 ·
  intro j1 j2 hj;dsimp only[B']
  by_cases h1j:j1=j0 <;> by_cases h2j:j2=j0
  · exact absurd (h1j.trans h2j.symm) hj
  ·
   subst h1j;rw[if_pos rfl,if_neg h2j]
   split_ifs with h2k
   ·
    subst h2k
    exact Set.disjoint_union_right.mpr ⟨(hM.f1 j1 j2 hj).mono_left Set.sdiff_subset,
     Set.disjoint_singleton_right.mpr (fun h=>h.2 rfl)⟩
   · exact (hM.f1 j1 j2 hj).mono_left Set.sdiff_subset
  ·
   subst h2j;rw[if_neg h1j,if_pos rfl]
   split_ifs with h1k
   ·
    subst h1k
    exact Set.disjoint_union_left.mpr ⟨(hM.f1 j1 j2 hj).mono_right Set.sdiff_subset,
     Set.disjoint_singleton_left.mpr (fun h=>h.2 rfl)⟩
   · exact (hM.f1 j1 j2 hj).mono_right Set.sdiff_subset
  ·
   rw[if_neg h1j,if_neg h2j]
   by_cases h1k:j1=k0 <;> by_cases h2k:j2=k0
   · exact absurd (h1k.trans h2k.symm) hj
   ·
    subst h1k;rw[if_pos rfl,if_neg h2k]
    exact Set.disjoint_union_left.mpr ⟨hM.f1 j1 j2 hj,
     Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hM.f1 j0 j2 (Ne.symm h2j)) hu)⟩
   ·
    subst h2k;rw[if_neg h1k,if_pos rfl]
    exact Set.disjoint_union_right.mpr ⟨hM.f1 j1 j2 hj,
     Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.f1 j0 j1 (Ne.symm h1j)) hu)⟩
   · rw[if_neg h1k,if_neg h2k];exact hM.f1 j1 j2 hj
 ·
  intro i j;dsimp only[B']
  split_ifs with hj hk
  · exact (hM.f2 i j0).mono_right Set.sdiff_subset
  ·
   exact Set.disjoint_union_right.mpr ⟨hM.f2 i k0,
    Set.disjoint_singleton_right.mpr (Set.disjoint_right.mp (hM.f2 i j0) hu)⟩
  · exact hM.f2 i j
 ·
  intro j;dsimp only[B']
  by_cases hj:j=j0
  · rw[if_pos hj];exact hnc
  ·
   rw[if_neg hj]
   by_cases hk:j=k0
   · rw[if_pos hk];exact y3
   · rw[if_neg hk];exact hM.f4 j
 ·
  intro i j;dsimp only[B']
  split_ifs with hj hk
  · exact jS G (hall i)
  · exact jM G Set.Subset.rfl Set.subset_union_left (hM.f5 i k0)
  · exact hM.f5 i j
 ·
  apply sF
  intro x
  by_cases hxu:x=u
  ·
   subst hxu
   refine Or.inr ⟨k0,?_⟩
   dsimp only[B'];rw[if_neg hjk.symm,if_pos rfl];exact Or.inr rfl
  ·
   rcases mB hS x with ⟨i,hi⟩ | ⟨j,hj⟩
   · exact Or.inl ⟨i,hi⟩
   ·
    refine Or.inr ⟨j,?_⟩
    dsimp only[B']
    split_ifs with h1 h2
    · exact⟨h1 ▸ hj,hxu⟩
    · exact Or.inl (h2 ▸ hj)
    · exact hj
 ·
  refine⟨k0,j0,hjk.symm,?_⟩
  dsimp only[B']
  rw[if_neg hjk.symm,if_pos rfl,if_pos rfl]
  obtain⟨z,hz,huz⟩:=y2
  exact⟨u,Or.inr rfl,z,hz,huz⟩
 ·
  intro j;dsimp only[B']
  split_ifs
  · omega
  · exact k2
  · rfl
omit [Fintype V] in
lemma cN {A B:Fin 3 → Set V} (hM:KM G A B)
  (hS:(A 0∪A 1∪A 2)∪(B 0∪B 1∪B 2)=Set.univ)
  (j0:Fin 3) (F:Set V) {u:V}
  (hI:AM G (B j0) u A)
  (hhit:Hi G u ((B j0∪F)ᶜ)) :
  (∃ i0:Fin 3,Hi G u (A i0) ∧ ∀ i:Fin 3,i≠i0 → Jo G (B j0 \ {u}) (A i)) ∨
  ((∀ i:Fin 3,Jo G (B j0 \ {u}) (A i)) ∧
   ∃ k0:Fin 3,k0≠j0 ∧ Hi G u (B k0 \ F)):=by
 obtain⟨i0,hi0z⟩:=hI
 by_cases hj:Jo G (B j0 \ {u}) (A i0)
 ·
  have hall : ∀ i:Fin 3,Jo G (B j0 \ {u}) (A i):=by
   intro i;by_cases h:i=i0
   · exact h ▸ hj
   · exact hi0z i h
  obtain⟨y,hy,huy⟩:=hhit
  have y4:y ∉ B j0:=fun h=>hy (Or.inl h)
  have x5:y ∉ F:=fun h=>hy (Or.inr h)
  rcases mB hS y with ⟨i1,hyA⟩ | ⟨k0,hyB⟩
  · exact Or.inl ⟨i1,⟨y,hyA,huy⟩,fun i _ => hall i⟩
  ·
   have hk:k0≠j0:=fun h=>y4 (h ▸ hyB)
   exact Or.inr ⟨hall,k0,hk,y,⟨hyB,x5⟩,huy⟩
 · exact Or.inl ⟨i0,hU G (jS G (hM.f5 i0 j0)) hj,hi0z⟩
theorem fK (hk:IsKVertexConnected G 5)
  (hm:IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
  IsMinor (⊤ : SimpleGraph (Fin 5)) G:=by
 classical
 by_contra y5
 obtain⟨A0,B0,hv0⟩:=eV G hk (kM G hm)
 let bZ : ℕ := Fintype.card V+1
 let phi:(Fin 3 → Set V) × (Fin 3 → Set V) → ℕ := fun p =>
  bZ * bZ * ((p.2 0).ncard+(p.2 1).ncard+(p.2 2).ncard) +
  bZ * (p.2 0).ncard+(p.2 1).ncard
 let FS:Set ((Fin 3 → Set V) × (Fin 3 → Set V)):={p | VS G p.1 p.2}
 have hFne:FS.Nonempty:=⟨⟨A0,B0⟩,hv0⟩
 obtain⟨⟨A,B⟩,hv,hmin⟩:=Set.exists_min_image FS phi FS.toFinite hFne
 change VS G A B at hv
 rcases hv with ⟨hM,hS,heB⟩
 have hnoA : ∀ i1 i2,i1≠i2 → ¬ Jo G (A i1) (A i2) :=
  fun i1 i2 hne hjA=>y5 (kB G hM ⟨i1,i2,hne,hjA⟩ heB)
 have y6 : ∀ S:Set V,S.ncard ≤ Fintype.card V:=by
  intro S
  have:=Set.ncard_le_ncard (Set.subset_univ S)
  rwa[Set.ncard_univ,Nat.card_eq_fintype_card] at this
 have y7 : ∀ S:Set V,S.ncard < bZ:=fun S=>Nat.lt_succ_of_le (y6 S)
 have nV : ∀ {A' B' : Fin 3 → Set V},VS G A' B' →
   (B' 0).ncard+(B' 1).ncard+(B' 2).ncard <
    (B 0).ncard+(B 1).ncard+(B 2).ncard → False:=by
  intro A' B' hv' hlt
  have hb0:=y7 (B' 0)
  have hb1:=y7 (B' 1)
  have y8:phi ⟨A',B'⟩ < phi ⟨A,B⟩:=by
   dsimp only[phi]
   have h1:(B' 0).ncard+(B' 1).ncard+(B' 2).ncard+1 ≤
     (B 0).ncard+(B 1).ncard+(B 2).ncard:=hlt
   nlinarith
  exact y8.not_ge (hmin ⟨A',B'⟩ hv')
 have mK : ∀ (j0 i0:Fin 3) {u:V} (hu:u ∈ B j0)
   (hnc:(G.induce (B j0 \ {u})).Connected)
   (k4:Hi G u (A i0))
   (hI : ∀ i:Fin 3,i≠i0 → Jo G (B j0 \ {u}) (A i)),
   let B' : Fin 3 → Set V:=fun j=>if j=j0 then B j0 \ {u} else B j
   ∀ p q:Fin 3,p≠q → ¬ Jo G (B' p) (B' q):=by
  intro j0 i0 u hu hnc k4 hI B' p q hpq hJ
  obtain⟨hM',hT,hdec⟩:=mA G hM hS j0 i0 hu hnc k4 hI
  have hBeq:(fun j:Fin 3 => @ite _ (j=j0) (instDecidableEqFin 3 j j0) (B j0 \ {u}) (B j))=B' := by
   ext j;dsimp only[B'];split_ifs <;> rfl
  rw[hBeq] at hM' hT hdec
  exact nV ⟨hM',hT,p,q,hpq,hJ⟩ (by omega)
 have tO : ∀ (j0:Fin 3) (F:Set V),
   2 ≤ (B j0).ncard → Disjoint (B j0) F → F.ncard ≤ 3 → (((B j0)∪F)ᶜ).Nonempty →
   ∃ u1 ∈ B j0,∃ u2 ∈ B j0,u1≠u2 ∧
    (G.induce (B j0 \ {u1})).Connected ∧ (G.induce (B j0 \ {u2})).Connected ∧
    Hi G u1 (((B j0)∪F)ᶜ) ∧ Hi G u2 (((B j0)∪F)ᶜ) ∧
    AM G (B j0) u1 A:=by
  intro j0 F h1 hD hFc hout
  obtain⟨u1,hu1,u2,hu2,hne,hnc1,hnc2,hh1,hh2z⟩ :=
   tA G hk (hM.f4 j0) h1 hD hFc hout
  rcases aM G hne (fun i=>jS G (hM.f5 i j0)) with hm1z | hm2
  · exact⟨u1,hu1,u2,hu2,hne,hnc1,hnc2,hh1,hh2z,hm1z⟩
  · exact⟨u2,hu2,u1,hu1,hne.symm,hnc2,hnc1,hh2z,hh1,hm2⟩
 have b1:(B 0).ncard ≤ (B 1).ncard:=by
  have hv01:=vP G ⟨hM,hS,heB⟩ (Equiv.swap 0 1)
  have hle:=hmin ⟨A,B ∘ Equiv.swap 0 1⟩ hv01
  dsimp only[phi,Function.comp_apply] at hle
  have hs0:Equiv.swap (0:Fin 3) 1 0=1:=by decide
  have hs1:Equiv.swap (0:Fin 3) 1 1=0:=by decide
  have hs2:Equiv.swap (0:Fin 3) 1 2=2:=by decide
  rw[hs0,hs1,hs2] at hle
  have n7:2 ≤ bZ:=by have:=hk.1;dsimp only[bZ];omega
  nlinarith
 have b2:(B 1).ncard ≤ (B 2).ncard:=by
  have hv12:=vP G ⟨hM,hS,heB⟩ (Equiv.swap 1 2)
  have hle:=hmin ⟨A,B ∘ Equiv.swap 1 2⟩ hv12
  dsimp only[phi,Function.comp_apply] at hle
  have hs0:Equiv.swap (1:Fin 3) 2 0=0:=by decide
  have hs1:Equiv.swap (1:Fin 3) 2 1=2:=by decide
  have hs2:Equiv.swap (1:Fin 3) 2 2=1:=by decide
  rw[hs0,hs1,hs2] at hle
  nlinarith
 have b3:1 ≤ (B 0).ncard:=nP G (hM.f4 0)
 have b4:5 ≤ (B 0).ncard+(B 1).ncard+(B 2).ncard:=by
  by_contra hlt5
  have b5:(B 0∪B 1∪B 2).ncard ≤ 4:=by
   have h1:=Set.ncard_union_le (B 0∪B 1) (B 2)
   have h2:=Set.ncard_union_le (B 0) (B 1)
   omega
  refine nF G hk hM hS hnoA 0 (B 0∪B 1∪B 2) Set.Subset.rfl b5 ?_
  intro j
  have hsub:B j ⊆ B 0∪B 1∪B 2:=by
   fin_cases j
   · exact fun x hx=>Or.inl (Or.inl hx)
   · exact fun x hx=>Or.inl (Or.inr hx)
   · exact fun x hx=>Or.inr hx
  rw[Set.sdiff_eq_empty.mpr hsub]
  rintro⟨_,_,_,⟨⟩,_⟩
 have hO : ∀ S:Set V,S ⊆ B 0∪B 1∪B 2 → (Sᶜ).Nonempty:=by
  intro S hS
  obtain⟨a,ha⟩:=Set.nonempty_coe_sort.mp (hM.f3 0).nonempty
  refine⟨a,fun haS => ?_⟩
  rcases hS haS with (h | h) | h
  · exact Set.disjoint_left.mp (hM.f2 0 0) ha h
  · exact Set.disjoint_left.mp (hM.f2 0 1) ha h
  · exact Set.disjoint_left.mp (hM.f2 0 2) ha h
 by_cases b6:2 ≤ (B 0).ncard
 ·
  have b7:2 ≤ (B 1).ncard:=le_trans b6 b1
  have b8:2 ≤ (B 2).ncard:=le_trans b7 b2
  obtain⟨u1,hu1,_,_,_,n1,_,n2,_,n3⟩ :=
   tO 0 ∅ b6 (Set.disjoint_empty _) (by simp)
    (hO _ (by simp;exact fun x hx=>Or.inl (Or.inl hx)))
  have n4 : ¬ Jo G (B 1) (B 2) ∧
    ¬ Jo G (B 0 \ {u1}) (B 1) ∧ ¬ Jo G (B 0 \ {u1}) (B 2):=by
   rcases cN G hM hS 0 ∅ n3 n2 with
    ⟨i0,k4,hI⟩ | ⟨hall,k0,hk0z,n5⟩
   ·
    have hk0:=mK 0 i0 hu1 n1 k4 hI
    refine⟨?_,?_,?_⟩
    · simpa using hk0 1 2 (by decide)
    · simpa using hk0 0 1 (by decide)
    · simpa using hk0 0 2 (by decide)
   ·
    rw[Set.sdiff_empty] at n5
    obtain⟨hv',n6,_⟩:=mV G hM hS 0 k0 hk0z.symm hu1 n1 n5 hall
    let B' : Fin 3 → Set V:=fun j=>if j=0 then B 0 \ {u1} else if j=k0 then B k0∪{u1} else B j
    have y8:phi ⟨A,B'⟩ < phi ⟨A,B⟩:=by
     dsimp only[phi,B']
     have hc0:=n6 0
     have hc1:=n6 1
     have hc2:=n6 2
     have hb1:=y7 (B 1)
     have n7:2 ≤ bZ:=by have:=hk.1;dsimp only[bZ];omega
     obtain⟨m0,hm0⟩ : ∃ m0,(B 0).ncard=m0+2:=Nat.exists_eq_add_of_le' b6
     have hk0' : k0=0 ∨ k0=1 ∨ k0=2:=by fin_cases k0 <;> simp
     rcases hk0' with rfl | rfl | rfl
     · exact absurd rfl hk0z
     ·
      simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] at hc0 hc1 hc2 ⊢
      rw[hc0,hc1,hm0,show m0+2 - 1=m0+1 from rfl];nlinarith
     ·
      simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] at hc0 hc1 hc2 ⊢
      rw[hc0,hc2,hm0,show m0+2 - 1=m0+1 from rfl];nlinarith
    exact False.elim (y8.not_ge (hmin ⟨A,B'⟩ hv'))
  have n8:Disjoint (B 1) {u1} :=
   Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.f1 0 1 (by decide)) hu1)
  obtain⟨v1,hv1,_,_,_,n9,_,m1,_,m2⟩ :=
   tO 1 {u1} b7 n8 (by simp)
    (hO _ (Set.union_subset (fun x hx=>Or.inl (Or.inr hx))
     (Set.singleton_subset_iff.mpr (Or.inl (Or.inl hu1)))))
  have m3 : ¬ Jo G (B 0) (B 2):=by
   rcases cN G hM hS 1 {u1} m2 m1 with
    ⟨i0,k4,hI⟩ | ⟨_,k0,hk0z,y,⟨hyBk,m4⟩,hv1y⟩
   ·
    have hk1:=mK 1 i0 hv1 n9 k4 hI
    simpa using hk1 0 2 (by decide)
   ·
    exfalso
    fin_cases k0
    · exact n4.2.1 ⟨y,⟨hyBk,m4⟩,v1,hv1,hv1y.symm⟩
    · exact hk0z rfl
    · exact n4.1 ⟨v1,hv1,y,hyBk,hv1y⟩
  have m5:Jo G (B 0) (B 1):=by
   obtain⟨j1,j2,hj,hJ⟩:=heB
   fin_cases j1 <;> fin_cases j2
   · exact absurd rfl hj
   · exact hJ
   · exact absurd hJ m3
   · exact jS G hJ
   · exact absurd rfl hj
   · exact absurd hJ n4.1
   · exact absurd (jS G hJ) m3
   · exact absurd (jS G hJ) n4.1
   · exact absurd rfl hj
  obtain⟨w1,hw1,_,_,_,m6,_,m7,_,m8⟩ :=
   tO 2 ∅ b8 (Set.disjoint_empty _) (by simp)
    (hO _ (by simp))
  rcases cN G hM hS 2 ∅ m8 m7 with
   ⟨i0,k4,hI⟩ | ⟨_,k0,hk0z,y,⟨hyBk,_⟩,hw1y⟩
  ·
   have hk2:=mK 2 i0 hw1 m6 k4 hI 0 1 (by decide)
   exact hk2 (by simpa using m5)
  ·
   fin_cases k0
   · exact m3 ⟨y,hyBk,w1,hw1,hw1y.symm⟩
   · exact n4.1 ⟨y,hyBk,w1,hw1,hw1y.symm⟩
   · exact hk0z rfl
 ·
  have m9:(B 0).ncard=1:=by omega
  by_cases b7:2 ≤ (B 1).ncard
  ·
   have b8:2 ≤ (B 2).ncard:=le_trans b7 b2
   have t1 : ∀ {u:V},u ∈ B 1 → (G.induce (B 1 \ {u})).Connected →
     Hi G u ((B 1∪B 0)ᶜ) → AM G (B 1) u A →
     ¬ Jo G (B 0) (B 2) ∧ ¬ Jo G (B 1 \ {u}) (B 0) ∧ ¬ Jo G (B 1 \ {u}) (B 2):=by
    intro u hu hnc hhit hm_u
    rcases cN G hM hS 1 (B 0) hm_u hhit with
     ⟨i0,k4,hI⟩ | ⟨hall,k0,hk0z,y,⟨hyBk,o1⟩,huy⟩
    ·
     have hk1:=mK 1 i0 hu hnc k4 hI
     exact⟨by simpa using hk1 0 2 (by decide),
        by simpa using hk1 1 0 (by decide),
        by simpa using hk1 1 2 (by decide)⟩
    ·
     exfalso
     fin_cases k0
     · exact o1 hyBk
     · exact hk0z rfl
     ·
      obtain⟨hv',n6,_⟩ :=
       mV G hM hS 1 2 (by decide) hu hnc ⟨y,hyBk,huy⟩ hall
      let B' : Fin 3 → Set V:=fun j=>if j=1 then B 1 \ {u} else if j=(2:Fin 3) then B 2∪{u} else B j
      have y8:phi ⟨A,B'⟩ < phi ⟨A,B⟩:=by
       dsimp only[phi,B']
       have hc0:=n6 0;have hc1:=n6 1;have hc2:=n6 2
       obtain⟨m1,hm1⟩ : ∃ m1,(B 1).ncard=m1+2:=Nat.exists_eq_add_of_le' b7
       simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] at hc0 hc1 hc2 ⊢
       rw[hc1,hc2,hm1,show m1+2 - 1=m1+1 from rfl];nlinarith
      exact y8.not_ge (hmin ⟨A,B'⟩ hv')
   obtain⟨u1,hu1,u2,hu2,hne_u,n1,o2,n2,o3,n3⟩ :=
    tO 1 (B 0) b7 (hM.f1 1 0 (by decide)) (by omega)
     (hO _ (Set.union_subset (fun x hx=>Or.inl (Or.inr hx))
      (fun x hx=>Or.inl (Or.inl hx))))
   obtain⟨m3,o4,o5⟩:=t1 hu1 n1 n2 n3
   have o6:Hi G u1 (B 0) ∨ Hi G u1 (B 2):=by
    obtain⟨j1,j2,hj,x,hx,y,hy,hxy⟩:=heB
    fin_cases j1 <;> fin_cases j2
    · exact absurd rfl hj
    ·
     by_cases hyu:y=u1
     · exact Or.inl ⟨x,hx,hyu ▸ hxy.symm⟩
     · exact absurd ⟨y,⟨hy,hyu⟩,x,hx,hxy.symm⟩ o4
    · exact absurd ⟨x,hx,y,hy,hxy⟩ m3
    ·
     by_cases hxu:x=u1
     · exact Or.inl ⟨y,hy,hxu ▸ hxy⟩
     · exact absurd ⟨x,⟨hx,hxu⟩,y,hy,hxy⟩ o4
    · exact absurd rfl hj
    ·
     by_cases hxu:x=u1
     · exact Or.inr ⟨y,hy,hxu ▸ hxy⟩
     · exact absurd ⟨x,⟨hx,hxu⟩,y,hy,hxy⟩ o5
    · exact absurd ⟨y,hy,x,hx,hxy.symm⟩ m3
    ·
     by_cases hyu:y=u1
     · exact Or.inr ⟨x,hx,hyu ▸ hxy.symm⟩
     · exact absurd ⟨y,⟨hy,hyu⟩,x,hx,hxy.symm⟩ o5
    · exact absurd rfl hj
   have o7 : ¬ AM G (B 1) u2 A:=by
    intro hm_u2
    obtain⟨_,o8,o9⟩:=t1 hu2 o2 o3 hm_u2
    rcases o6 with hh0 | hh2
    · exact o8 ⟨u1,⟨hu1,hne_u⟩,hh0⟩
    · exact o9 ⟨u1,⟨hu1,hne_u⟩,hh2⟩
   have l1:Disjoint (B 2) {u1} :=
    Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.f1 1 2 (by decide)) hu1)
   have t2 : ∀ {w:V},w ∈ B 2 → (G.induce (B 2 \ {w})).Connected →
     Hi G w ((B 2∪{u1})ᶜ) → AM G (B 2) w A →
     ¬ Jo G (B 0) (B 1) ∧ ¬ Jo G (B 1) (B 2 \ {w}):=by
    intro w hw hnc hhit hm_w
    rcases cN G hM hS 2 {u1} hm_w hhit with
     ⟨i0,k4,hI⟩ | ⟨_,k0,hk0z,y,⟨hyBk,m4⟩,hwy⟩
    ·
     have hk2:=mK 2 i0 hw hnc k4 hI
     exact⟨by simpa using hk2 0 1 (by decide),
        by simpa using hk2 1 2 (by decide)⟩
    ·
     exfalso
     fin_cases k0
     · exact m3 ⟨y,hyBk,w,hw,hwy.symm⟩
     · exact o5 ⟨y,⟨hyBk,m4⟩,w,hw,hwy.symm⟩
     · exact hk0z rfl
   obtain⟨w1,hw1,w2,hw2,hne_w,m6,l2,m7,l3,m8⟩ :=
    tO 2 {u1} b8 l1 (by simp)
     (hO _ (Set.union_subset (fun x hx=>Or.inr hx)
      (Set.singleton_subset_iff.mpr (Or.inl (Or.inr hu1)))))
   obtain⟨l4,l5⟩:=t2 hw1 m6 m7 m8
   have l6:Hi G u1 (B 2) :=
    o6.resolve_left (fun hh0=>l4 (jS G ⟨u1,hu1,hh0⟩))
   have l7:G.Adj u1 w1:=by
    obtain⟨y,hyB2,huy⟩:=l6
    by_cases hyw:y=w1
    · exact hyw ▸ huy
    · exact False.elim (l5 ⟨u1,hu1,y,⟨hyB2,hyw⟩,huy⟩)
   have l8 : ¬ AM G (B 2) w2 A:=by
    intro hm_w2
    obtain⟨_,l9⟩:=t2 hw2 l2 l3 hm_w2
    exact l9 ⟨u1,hu1,w1,⟨hw1,hne_w⟩,l7⟩
   obtain⟨p1,p2,hp,hnp1,hnp2⟩:=nA G o7
   obtain⟨q1,q2,hq,hnq1,hnq2⟩:=nA G l8
   obtain⟨i0,hip,hiq⟩:=tP p1 p2 q1 q2 hp hq
   have hn1 : ¬ Jo G (B 1 \ {u2}) (A i0):=by rcases hip with rfl | rfl <;> assumption
   have hn2 : ¬ Jo G (B 2 \ {w2}) (A i0):=by rcases hiq with rfl | rfl <;> assumption
   let S:Set V:=B 0∪({u2}∪{w2})
   have hSB:S ⊆ B 0∪B 1∪B 2:=by
    intro x hx
    rcases hx with hx0 | rfl | rfl
    · exact Or.inl (Or.inl hx0)
    · exact Or.inl (Or.inr hu2)
    · exact Or.inr hw2
   have r1:S.ncard ≤ 4:=by
    dsimp only[S]
    have h1:=Set.ncard_union_le (B 0) ({u2}∪{w2})
    have h2:=Set.ncard_union_le ({u2}:Set V) {w2}
    rw[Set.ncard_singleton,Set.ncard_singleton] at h2
    omega
   refine nF G hk hM hS hnoA i0 S hSB r1 ?_
   intro j
   fin_cases j
   ·
    intro ⟨x,_,y,⟨hy0,z7⟩,_⟩
    exact z7 (Or.inl hy0)
   ·
    intro hj1
    exact hn1 (jS G (jM G Set.Subset.rfl
     (fun y hy=>⟨hy.1,fun h=>hy.2 (Or.inr (Or.inl h))⟩) hj1))
   ·
    intro hj2
    exact hn2 (jS G (jM G Set.Subset.rfl
     (fun y hy=>⟨hy.1,fun h=>hy.2 (Or.inr (Or.inr h))⟩) hj2))
  ·
   have r3:(B 1).ncard=1:=by omega
   have b8:2 ≤ (B 2).ncard:=by omega
   have r4 : ∀ u ∈ B 2,∀ i:Fin 3,Jo G (B 2 \ {u}) (A i):=by
    intro u hu i0
    by_contra hnj
    let S:Set V:=B 0∪B 1∪{u}
    have hSB:S ⊆ B 0∪B 1∪B 2:=by
     intro x hx
     rcases hx with (hx0 | hx1) | rfl
     · exact Or.inl (Or.inl hx0)
     · exact Or.inl (Or.inr hx1)
     · exact Or.inr hu
    have r1:S.ncard ≤ 4:=by
     dsimp only[S]
     have h1:=Set.ncard_union_le (B 0∪B 1) {u}
     have h2:=Set.ncard_union_le (B 0) (B 1)
     rw[Set.ncard_singleton] at h1
     omega
    refine nF G hk hM hS hnoA i0 S hSB r1 ?_
    intro j
    fin_cases j
    · intro ⟨_,_,y,⟨hy0,z7⟩,_⟩;exact z7 (Or.inl (Or.inl hy0))
    · intro ⟨_,_,y,⟨hy1,z7⟩,_⟩;exact z7 (Or.inl (Or.inr hy1))
    ·
     intro hj2
     exact hnj (jS G (jM G Set.Subset.rfl
      (fun y hy=>⟨hy.1,fun h=>hy.2 (Or.inr h)⟩) hj2))
   have r5:Disjoint (B 2) (B 0∪B 1) :=
    Set.disjoint_union_right.mpr ⟨hM.f1 2 0 (by decide),hM.f1 2 1 (by decide)⟩
   have r6:(B 0∪B 1).ncard ≤ 3:=by
    have:=Set.ncard_union_le (B 0) (B 1);omega
   obtain⟨u1,hu1,u2,hu2,hne_u,n1,o2,n2,o3⟩ :=
    tA G hk (hM.f4 2) b8 r5 r6
     (hO _ (fun x hx=>by
      rcases hx with hx2 | hx0 | hx1
      · exact Or.inr hx2
      · exact Or.inl (Or.inl hx0)
      · exact Or.inl (Or.inr hx1)))
   have kC : ∀ {u:V},u ∈ B 2 → (G.induce (B 2 \ {u})).Connected →
     Hi G u ((B 2∪(B 0∪B 1))ᶜ) →
     ¬ Jo G (B 0) (B 1) ∧ ¬ Jo G (B 0) (B 2 \ {u}) ∧ ¬ Jo G (B 1) (B 2 \ {u}):=by
    intro u hu hnc hhit
    have hm_u:AM G (B 2) u A:=⟨0,fun i _ => r4 u hu i⟩
    rcases cN G hM hS 2 (B 0∪B 1) hm_u hhit with
     ⟨i0,k4,hI⟩ | ⟨_,k0,hk0z,y,⟨hyBk,r7⟩,_⟩
    ·
     have hk2:=mK 2 i0 hu hnc k4 hI
     exact⟨by simpa using hk2 0 1 (by decide),
        by simpa using hk2 0 2 (by decide),
        by simpa using hk2 1 2 (by decide)⟩
    ·
     exfalso
     fin_cases k0
     · exact r7 (Or.inl hyBk)
     · exact r7 (Or.inr hyBk)
     · exact hk0z rfl
   obtain⟨r8,r9,s1⟩:=kC hu1 n1 n2
   obtain⟨_,s2,s3⟩:=kC hu2 o2 o3
   obtain⟨j1,j2,hj,x,hx,y,hy,hxy⟩:=heB
   fin_cases j1 <;> fin_cases j2
   · exact hj rfl
   · exact r8 ⟨x,hx,y,hy,hxy⟩
   ·
    by_cases hyu1:y=u1
    · exact s2 ⟨x,hx,y,⟨hy,hyu1 ▸ hne_u⟩,hxy⟩
    · exact r9 ⟨x,hx,y,⟨hy,hyu1⟩,hxy⟩
   · exact r8 ⟨y,hy,x,hx,hxy.symm⟩
   · exact hj rfl
   ·
    by_cases hyu1:y=u1
    · exact s3 ⟨x,hx,y,⟨hy,hyu1 ▸ hne_u⟩,hxy⟩
    · exact s1 ⟨x,hx,y,⟨hy,hyu1⟩,hxy⟩
   ·
    by_cases hxu1:x=u1
    · exact s2 ⟨y,hy,x,⟨hx,hxu1 ▸ hne_u⟩,hxy.symm⟩
    · exact r9 ⟨y,hy,x,⟨hx,hxu1⟩,hxy.symm⟩
   ·
    by_cases hxu1:x=u1
    · exact s3 ⟨y,hy,x,⟨hx,hxu1 ▸ hne_u⟩,hxy.symm⟩
    · exact s1 ⟨y,hy,x,⟨hx,hxu1⟩,hxy.symm⟩
   · exact hj rfl
end GH
end SH
private theorem wF :
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
   ¬ OMA.S_opg_high_connectivity_no_k_n.IsMinor (⊤ : SimpleGraph (Fin 5)) G →
   ¬ OMA.S_opg_high_connectivity_no_k_n.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G →
   OMA.S_opg_high_connectivity_no_k_n.IsPlanar G := by
 intro V hfin G hnK5 hnK33
 classical
 by_cases hle2 : Fintype.card V ≤ 2
 ·
  obtain ⟨pos, hpos⟩ := A1.qke G hle2
  exact A1.qdf hpos
 ·
  have hV3 : 3 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hwf : A6.zz G := ⟨hnK5, hnK33⟩
  obtain ⟨G', hle, qcs, hwf'⟩ := A6.qfg G hwf
  obtain ⟨D, _, M, hg0, e, he⟩ :=
   A6.qhk (Fintype.card V) V G' rfl (by omega) qcs hwf'
  exact A1.qhz G hV3 M hg0 e (fun u v huv => (he u v).mp (hle huv))

theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R1_H1_R1.H2 := by
 refine ⟨0, fun V _ G _ hk hnK5 => ?_⟩
 classical
 have hnK33 : ¬ OMA.S_opg_high_connectivity_no_k_n.IsMinor
     (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
   fun hK33 => hnK5 (SH.fK G hk hK33)
 have hwf : A6.zz (G.induce (((∅ : Finset V) : Set V)ᶜ)) :=
   A6.qa8 (A6.qiq G _) ⟨hnK5, hnK33⟩
 exact ⟨∅, rfl, wF _ (G.induce (((∅ : Finset V) : Set V)ᶜ)) hwf.1 hwf.2⟩
