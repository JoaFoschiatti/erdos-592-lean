import Rango

/-!
# Normalización de la parte positiva

Si no hay triángulo azul, los vecinos azules de un punto son un conjunto
rojo. En un bloque de tipo τ·τ, con τ una potencia numerable de ω,
se elige o bien una copia dentro de tal vecindad o bien un punto en
cada una de las τ fibras. La elección se efectúa siguiendo una enumeración.
-/

noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w u


variable {V : Type u} {b : Ordinal.{w}} {R : V → V → Prop}
variable {G : V → V → Prop}

private def lugar {α : Ordinal.{w}} (i : α.ToType) : Ordinal.{w} :=
  (Ordinal.ToType.mk.symm i).val

private theorem lugar_menor {α : Ordinal.{w}} (i : α.ToType) :
    lugar i < α := (Ordinal.ToType.mk.symm i).property

private theorem lugar_orden {α : Ordinal.{w}} {i j : α.ToType} (h : i<j) :
    lugar i < lugar j := Ordinal.ToType.mk.symm.lt_iff_lt.mpr h

private theorem titulo (A : Set ((ω^b):Ordinal.{w}).ToType) (h : Alta (· < ·) b A) :
    ω^b ≤ typeLT A := by
  classical
  let f := fun i => if u : i ∈ A then typein (α:=A) (· < ·) ⟨i,u⟩ else 0
  have t (i) (hi : i ∈ A) : f i = typein (α:=A) (· < ·) ⟨i,hi⟩ := by
    dsimp [f];split
    · rfl
    · contradiction
  apply h.cota f
  · intro i hi;rw [t i hi];exact typein_lt_type _ _
  intro i hi j hj lt
  rw [t i hi,t j hj]
  exact (typein_lt_typein _).mpr lt

private theorem sucesion_ordenada (A : Set ((ω^b):Ordinal.{w}).ToType) (h : Alta (· < ·) b A) :
    ∃ e : ((ω^b):Ordinal.{w}).ToType → ((ω^b):Ordinal.{w}).ToType, (∀ i, e i ∈ A) ∧ StrictMono e := by
  let q := fun i : ((ω^b):Ordinal.{w}).ToType => enum (α:=A) (· < ·)
    ⟨lugar i,(lugar_menor i).trans_le (titulo A h)⟩
  refine ⟨fun i => (q i).val,fun _ => (q _).property,?_⟩
  intro i j lt
  change q i < q j
  exact enum_lt_enum.mpr (lugar_orden lt)

private theorem alta_univ (b : Ordinal.{w}) : Alta (· < ·) b (univ : Set ((ω^b):Ordinal.{w}).ToType) := by
  classical
  let e := fun i => if h : i < ω^b then Ordinal.ToType.mk ⟨i,h⟩
                    else Ordinal.ToType.mk ⟨0,opow_pos b omega0_pos⟩
  apply Copia.alta
  have eq (i) (hi : i<ω^b) : e i = Ordinal.ToType.mk ⟨i,hi⟩ := by
    dsimp [e];split
    · rfl
    · contradiction
  refine ⟨e,fun _ _ => trivial,?_⟩
  intro i j lt hj
  rw [eq i (lt.trans hj),eq j hj]
  exact Ordinal.ToType.mk.lt_iff_lt.mpr lt

private theorem visitar (h : (ω^b).card ≤ ℵ₀) :
    ∃ e : ℕ → ((ω^b):Ordinal.{w}).ToType, Function.Surjective e := by
  classical
  have t : #((ω^b):Ordinal.{w}).ToType ≤ #(ULift.{w} ℕ) := by simpa using h
  obtain ⟨u⟩ := t
  let e : ((ω^b):Ordinal.{w}).ToType ↪ ℕ := u.trans Equiv.ulift.toEmbedding
  let d := Ordinal.ToType.mk (o:=ω^b) ⟨0,opow_pos b omega0_pos⟩
  let v := fun n => if z : ∃ q, e q=n then z.choose else d
  refine ⟨v,fun y => ⟨e y,?_⟩⟩
  dsimp [v]
  split
  · next g => exact e.injective g.choose_spec
  · next a => exact (a ⟨y,rfl⟩).elim

private def avanzar (f : ∀ n, (Fin n → V) → V) (n : ℕ) : V :=
  f n (fun i => avanzar f i.val)
termination_by n

def Rojo (R G : V → V → Prop) (S : Set V) (b : Ordinal.{w}) :=
  ∃ e : ((ω^b):Ordinal.{w}).ToType → V, (∀ i, e i ∈ S) ∧
    ∀ i j, i < j → R (e i) (e j) ∧ ¬ G (e i) (e j)

private theorem transversal (h : (ω^b).card ≤ ℵ₀)
    (sim : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (S : Set V) (F : ((ω^b):Ordinal.{w}).ToType → ((ω^b):Ordinal.{w}).ToType → V)
    (inS : ∀ i j, F i j ∈ S)
    (interno : ∀ i a d, a<d → R (F i a) (F i d))
    (externo : ∀ i j, i<j → ∀ a d, R (F i a) (F j d)) : Rojo R G S b := by
  classical
  by_contra contra
  have libre (i : ((ω^b):Ordinal.{w}).ToType) (n : ℕ) (v : Fin n → V) :
      ∃ t, ∀ j, ¬G (v j) (F i t) := by
    by_contra! no
    choose r hr using no
    obtain ⟨k,hk,a⟩ := (alta_univ b).pocos_colores (fun x => (r x).val) n
      (fun x _ => (r x).isLt)
    obtain ⟨e,he,m⟩ := sucesion_ordenada _ a
    have vecino (x) : G (v ⟨k,hk⟩) (F i (e x)) := by
      have l : r (e x) = ⟨k,hk⟩ := Fin.ext (he x).2
      rw [←l];exact hr _
    apply contra
    exact ⟨fun x => F i (e x),fun x => inS _ _, fun x y lt =>
        ⟨interno i _ _ (m lt),tri _ _ _ (vecino x) (vecino y)⟩⟩
  choose sel evita using libre
  obtain ⟨e,sur⟩ := visitar h
  let f := fun n v => F (e n) (sel (e n) n v)
  let y := avanzar f
  have forma (n) : y n = F (e n) (sel (e n) n (fun i => y i.val)) := by
    unfold y; rw [avanzar]
  have azul_no (m n : ℕ) (l : m<n) : ¬G (y m) (y n) := by
    rw [forma n]
    exact evita (e n) n (fun t => y t.val) ⟨m,l⟩
  choose ind hi using sur
  refine contra ⟨fun x => y (ind x),?_,?_⟩
  · intro x
    dsimp only;rw [forma]
    exact inS _ _
  intro i j lt
  constructor
  · dsimp only;rw [forma (ind i),forma (ind j)]
    exact externo _ _ (by rwa [hi,hi]) _ _
  have ne : ind i ≠ ind j := fun eq => lt.ne ((hi i).symm.trans ((congrArg e eq).trans (hi j)))
  exact (lt_or_gt_of_ne ne).elim (azul_no _ _) (fun l g => azul_no _ _ l (sim g))

theorem bloque_rojo (h : (ω^b).card ≤ ℵ₀)
    (sim : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (S : Set V) (c : Copia R S (ω^(b+b))) : Rojo R G S b := by
  rw [opow_add] at c
  obtain ⟨f,mem,ord⟩ := c
  let τ := ω^b
  let u := fun i j : τ.ToType => τ * lugar i + lugar j
  have bound i j : u i j < τ * (lugar i + 1) := by
    dsimp [u];rw [mul_add,mul_one,add_lt_add_iff_left];exact lugar_menor _
  have le (i : τ.ToType) : lugar i + 1 ≤ τ := by
    rw [← Order.succ_eq_add_one];exact Order.succ_le_of_lt (lugar_menor _)
  have ok i j : u i j < τ * τ := (bound _ _).trans_le (mul_le_mul_right (le i) _)
  apply transversal h sim tri S (fun i j => f (u i j)) (fun i j => mem _ (ok i j))
  · intro i a d g
    exact ord _ _ ((add_lt_add_iff_left _).mpr (lugar_orden g)) (ok i d)
  intro i j l a d
  have t : lugar i+1 ≤ lugar j := by
    rw [← Order.succ_eq_add_one];exact Order.succ_le_of_lt (lugar_orden l)
  exact ord _ _ ((bound i a).trans_le ((mul_le_mul_right t _).trans le_self_add)) (ok j d)

private def offset (u : ℕ → Ordinal.{w}) : ℕ → Ordinal.{w}
  | 0 => 0
  | n+1 => offset u n + ω^(u n+u n)

private theorem offset_mono (u : ℕ → Ordinal.{w}) : Monotone (offset u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [offset]
  exact le_self_add

private theorem espacio {d : Ordinal.{w}} {u : ℕ → Ordinal.{w}}
    (h : ∀ i, u i < ω^d) (i : ℕ) : offset u i < ω^(ω^d) := by
  induction i with
  | zero => exact opow_pos _ omega0_pos
  | succ i ih =>
    rw [offset]
    exact isPrincipal_add_omega0_opow _ ih ((opow_lt_opow_iff_right one_lt_omega0).mpr
      (isPrincipal_add_omega0_opow _ (h i) (h i)))

/-- Un bloque para cada cabecera. Las parejas con la misma cabecera
quedan rojas y la asignación respeta el orden entre bloques. -/
theorem normalizar {d : Ordinal.{w}} {u : ℕ → Ordinal.{w}}
    (h : (ω^(ω^d)).card ≤ ℵ₀) (l : ∀ i, u i < ω^d)
    (sim : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (S : Set V) (c : Copia R S (ω^(ω^d))) :
    ∃ e : ∀ i : ℕ, (ω^(u i)).ToType → V,
      (∀ i x, e i x ∈ S) ∧
      (∀ i, ∀ x y, x<y → R (e i x) (e i y) ∧ ¬ G (e i x) (e i y)) ∧
      (∀ i j, i<j → ∀ x y, R (e i x) (e j y)) := by
  obtain ⟨f,mem,ord⟩ := c
  let B := fun i => {x | ∃ t < ω^(u i+u i), f (offset u i + t) = x}
  have dentro (i : ℕ) (t : Ordinal.{w}) (ht : t < ω^(u i + u i)) :
      offset u i + t < offset u (i+1) := by
    rw [offset]
    exact (add_lt_add_iff_left _).mpr ht
  have obra (i : ℕ) : Rojo R G (B i) (u i) := by
    have hc := (Ordinal.card_le_card
      ((opow_le_opow_iff_right one_lt_omega0).mpr (l i).le)).trans h
    apply bloque_rojo hc sim tri
    refine ⟨fun t => f (offset u i+t),fun _ ht => ⟨_,ht,rfl⟩,?_⟩
    intro x y a b
    exact ord _ _ ((add_lt_add_iff_left _).mpr a) ((dentro i _ b).trans (espacio l _))
  choose e he rojo using obra
  refine ⟨e,?_,rojo,?_⟩
  · intro i x
    obtain ⟨t,ht,r⟩ := he i x
    rw [←r]
    exact mem _ ((dentro _ _ ht).trans (espacio l _))
  intro i j ij x y
  obtain ⟨v,hv,a⟩ := he i x
  obtain ⟨t,ht,b⟩ := he j y
  rw [←a,←b]
  have le := offset_mono u (show i+1≤j from ij)
  exact ord _ _ ((dentro i v hv).trans_le (le.trans le_self_add))
    ((dentro j t ht).trans (espacio l _))

end Particion592.Rangos
#print axioms Particion592.Rangos.bloque_rojo
#print axioms Particion592.Rangos.normalizar
