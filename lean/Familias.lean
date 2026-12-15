import Rango

/-!
# Construcción por etapas de un conjunto de tipo completo

La parte local de la prueba positiva proporciona ampliaciones de cualquier
registro finito de prefijos. Este módulo da el paso de esa hipótesis local
a una única familia homogénea. El tipo de los prefijos puede incluir
ultrafiltros y no tiene por qué ser numerable. Basta poder enumerar los
ordinales estrictamente menores que el exponente buscado.
-/

noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w u v

/-- Los resultados que completan un prefijo p pertenecen a su dominio.
Los prefijos terminales tienen rango cero y llevan incorporada la última
parte, sin marcas. Se ordenan las distintas extensiones de un padre por
el primer dato nuevo, recogido en fecha. -/
structure Familia (P : Type u) (V : Type v) (r rojo : V → V → Prop) where
  raiz : P
  grado : P → Ordinal.{w}
  fecha : P → ℕ
  dominio : P → Set V
  hijo : P → P → Prop
  legal : List P → Prop
  inicial : legal [raiz]
  baja : ∀ p q, hijo p q → grado q < grado p
  contiene : ∀ p q, hijo p q → dominio q ⊆ dominio p
  orden : ∀ p q t, hijo p q → hijo p t → fecha q < fecha t → Antes r (dominio q) (dominio t)
  ampliar : ∀ L, legal L → ∀ p ∈ L, ∀ b < grado p, ∀ n : ℕ,
      ∃ q, legal (q :: L) ∧ hijo p q ∧ b ≤ grado q ∧ n < fecha q
  completo : ∀ L, legal L → ∀ p ∈ L, grado p = 0 → (dominio p).Nonempty
  homogeneo : ∀ L, legal L → ∀ p ∈ L, grado p = 0 → ∀ q ∈ L, grado q = 0 →
      ∀ x ∈ dominio p, ∀ y ∈ dominio q, r x y → rojo x y

namespace Familia
variable {P : Type u} {V : Type v} {r C : V → V → Prop}
variable (F : Familia.{w,u,v} P V r C)

private def atendido (n : ℕ) (p : P) (b : Ordinal.{w}) (L : List P) :=
  ∃ q ∈ L, F.hijo p q ∧ b ≤ F.grado q ∧ n < F.fecha q

private theorem atender (n : ℕ) (L : List P) (hl : F.legal L)
    (J : List (P × Ordinal.{w})) (hj : ∀ j ∈ J, j.1 ∈ L) :
    ∃ M : List P, F.legal M ∧ L ⊆ M ∧
      ∀ j ∈ J, j.2 < F.grado j.1 → F.atendido n j.1 j.2 M := by
  induction J with
  | nil => exact ⟨L, hl, List.Subset.refl _, by simp⟩
  | cons j J ih =>
    obtain ⟨M, hm, incluidos, listo⟩ := ih fun t h => hj _ (List.mem_cons_of_mem _ h)
    by_cases pide : j.2 < F.grado j.1
    · obtain ⟨q, hq, h, k, e⟩ := F.ampliar M hm _ (incluidos (hj j List.mem_cons_self)) _ pide n
      refine ⟨q::M, hq, List.subset_cons_of_subset q incluidos, ?_⟩
      intro i hi lt
      rcases List.mem_cons.mp hi with rfl|ht
      · exact ⟨q,List.mem_cons_self,h,k,e⟩
      obtain ⟨u,hu,resto⟩ := listo i ht lt
      exact ⟨u,List.mem_cons_of_mem q hu,resto⟩
    refine ⟨M,hm,incluidos,?_⟩
    intro i hi lt
    rcases List.mem_cons.mp hi with rfl|ht
    · exact (pide lt).elim
    exact listo i ht lt

private abbrev Registro := {L : List P // F.legal L}

private theorem ronda (e : ℕ → Ordinal.{w}) (n : ℕ) (L : F.Registro) :
    ∃ M : F.Registro, L.val ⊆ M.val ∧
       ∀ p ∈ L.val, ∀ i ≤ n, e i < F.grado p → F.atendido n p (e i) M.val := by
  let J := L.val ×ˢ ((List.range (n+1)).map e)
  have ok : ∀ j ∈ J, j.1 ∈ L.val := by
    rintro ⟨p,b⟩ h
    exact (List.mem_product.mp h).1
  obtain ⟨M,hm,sub,done⟩ := F.atender n _ L.property J ok
  refine ⟨⟨M,hm⟩,sub,?_⟩
  intro p hp i le h
  exact done (p,e i) (List.mem_product.mpr
    ⟨hp,List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩⟩) h

private def agenda (e : ℕ → Ordinal.{w}) : ℕ → F.Registro
  | 0 => ⟨[F.raiz],F.inicial⟩
  | n+1 => (F.ronda e n (agenda e n)).choose

private theorem conserva (e : ℕ → Ordinal.{w}) {i j : ℕ} (h : i ≤ j) :
    (F.agenda e i).val ⊆ (F.agenda e j).val := by
  induction j, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    rw [agenda]
    exact List.Subset.trans ih (F.ronda e j _).choose_spec.1

private def usados (e : ℕ → Ordinal.{w}) : Set P :=
  {p | ∃ n, p ∈ (F.agenda e n).val}

private theorem ofrece (e : ℕ → Ordinal.{w})
    (enumera : ∀ b < F.grado F.raiz, ∃ n, e n = b)
    {p : P} (hp : p ∈ F.usados e) (le : F.grado p ≤ F.grado F.raiz)
    {b : Ordinal.{w}} (lt : b < F.grado p) (n : ℕ) :
    ∃ q ∈ F.usados e, F.hijo p q ∧ b ≤ F.grado q ∧ n < F.fecha q := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,rfl⟩ := enumera b (lt.trans_le le)
  let k := i+j+n
  have h : p ∈ (F.agenda e k).val := F.conserva e (show i≤k by unfold k; omega) hi
  obtain ⟨q,hq,r,ge,t⟩ :=
    (F.ronda e k (F.agenda e k)).choose_spec.2 p h j (by unfold k; omega) lt
  exact ⟨q,⟨k+1,hq⟩,r,ge,(show n ≤ k by unfold k; omega).trans_lt t⟩

def salidas (e : ℕ → Ordinal.{w}) : Set V :=
  {x | ∃ p ∈ F.usados e, F.grado p = 0 ∧ x ∈ F.dominio p}

theorem salidas_rojas (e : ℕ → Ordinal.{w}) :
    ∀ x ∈ F.salidas e, ∀ y ∈ F.salidas e, r x y → C x y := by
  rintro x ⟨p,⟨i,hp⟩,p0,hx⟩ y ⟨q,⟨j,hq⟩,q0,hy⟩
  exact F.homogeneo _ (F.agenda e (max i j)).property
    _ (F.conserva e (le_max_left i j) hp) p0 _ (F.conserva e (le_max_right i j) hq) q0 x hx y hy

private theorem altura (e : ℕ → Ordinal.{w})
    (enumera : ∀ b < F.grado F.raiz, ∃ n, e n = b)
    (a : Ordinal.{w}) (p : P) (hp : p ∈ F.usados e)
    (eq : F.grado p = a) (le : a ≤ F.grado F.raiz) :
    Alta r a (F.salidas e ∩ F.dominio p) := by
  induction a using WellFoundedLT.induction generalizing p with
  | ind a ih =>
    have ext (b) (lt : b<a) (n : ℕ) :
        ∃ q, F.hijo p q ∧ n < F.fecha q ∧ Alta r b (F.salidas e ∩ F.dominio q) := by
      obtain ⟨q,hq,h,k,t⟩ := F.ofrece e enumera hp (eq.le.trans le) (lt.trans_eq eq.symm) n
      have bajo := (F.baja p q h).trans_eq eq
      exact ⟨q,h,t,(ih _ bajo q hq rfl (bajo.le.trans le)).bajar k⟩
    rw [Alta]
    constructor
    · by_cases h : a=0
      · obtain ⟨i,hi⟩ := hp
        obtain ⟨x,hx⟩ := F.completo _ (F.agenda e i).property p hi (eq.trans h)
        exact ⟨x,⟨p,⟨i,hi⟩,eq.trans h,hx⟩,hx⟩
      obtain ⟨q,hq,_,alto⟩ := ext 0 (pos_iff_ne_zero.mpr h) 0
      obtain ⟨x,hx,hdom⟩ := alto.hay
      exact ⟨x,hx,F.contiene _ _ hq hdom⟩
    intro b lt m
    suffices aux : ∀ n (S : Set V),
        (∀ q, F.hijo p q → n < F.fecha q → F.salidas e ∩ F.dominio q ⊆ S) →
        Cadena r (Alta r b) S m by
      exact aux 0 _ (fun _ h _ _ h1 => ⟨h1.1,F.contiene _ _ h h1.2⟩)
    induction m with
    | zero => exact fun _ _ _ => .cero _
    | succ m hyp =>
      intro n S inc
      obtain ⟨q,hq,nn,alto⟩ := ext b lt n
      let A := F.salidas e ∩ F.dominio q
      let B := {y ∈ S | ∀ x ∈ A, r x y}
      refine .paso (inc _ hq nn) (show B ⊆ S from fun _ h => h.1)
        (fun x hx y hy => hy.2 x hx) alto (hyp (F.fecha q) _ ?_)
      intro t ht i y hy
      exact ⟨inc _ ht (nn.trans i) hy,fun x hx => F.orden _ _ _ hq ht i x hx.2 y hy.2⟩

theorem familia_roja (e : ℕ → Ordinal.{w})
    (enumera : ∀ b < F.grado F.raiz, ∃ n, e n = b) :
    ∃ S : Set V, S ⊆ F.dominio F.raiz ∧ Alta r (F.grado F.raiz) S ∧
      ∀ x ∈ S, ∀ y ∈ S, r x y → C x y := by
  have h : F.raiz ∈ F.usados e := ⟨0,List.mem_cons_self⟩
  exact ⟨_,inter_subset_right,F.altura e enumera _ _ h rfl le_rfl,
    fun _ hx _ hy => F.salidas_rojas e _ hx.1 _ hy.1⟩

end Familia


/-- Recíproco de Copia.alta en un buen orden del mismo universo. -/
theorem Alta.copia {V : Type w} [LinearOrder V] [WellFoundedLT V]
    {a : Ordinal.{w}} {S : Set V} (h : Alta (· < ·) a S) :
    Copia (· < ·) S (ω^a) := by
  classical
  let f := fun i => if hi : i ∈ S then typein (α:=S) (· < ·) ⟨i,hi⟩ else 0
  have valor (i : V) (hi : i ∈ S) : f i = typein (α:=S) (· < ·) ⟨i,hi⟩ := by
    dsimp [f]
    split
    · rfl
    · contradiction
  have tam : ω^a ≤ typeLT S := by
    apply h.cota f
    · intro i hi; rw [valor i hi]; exact typein_lt_type _ _
    intro i hi j hj lt
    rw [valor i hi,valor j hj]
    exact (typein_lt_typein _).mpr lt
  obtain ⟨d,_⟩ := h.hay
  let t := fun i (hi : i < ω^a) => enum (α:=S) (· < ·) ⟨i,hi.trans_le tam⟩
  let g := fun i => if hi : i < ω^a then (t i hi).val else d
  have eq (i) (hi : i < ω^a) : g i = (t i hi).val := by
    dsimp [g]
    split
    · rfl
    · contradiction
  refine ⟨g,?_,?_⟩
  · intro i hi;rw [eq i hi];exact (t i hi).property
  intro i j lt hj
  rw [eq i (lt.trans hj),eq j hj]
  change (t i (lt.trans hj)) < t j hj
  exact enum_lt_enum.mpr lt

theorem Familia.copia_roja {P : Type u} {V : Type w} [LinearOrder V] [WellFoundedLT V]
    {C : V → V → Prop} (F : Familia.{w,u,w} P V (· < ·) C)
    (e : ℕ → Ordinal.{w}) (enumera : ∀ b < F.grado F.raiz, ∃ n, e n = b) :
    ∃ S : Set V, S ⊆ F.dominio F.raiz ∧ Copia (· < ·) S (ω^(F.grado F.raiz)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → C x y := by
  obtain ⟨S,sub,h,c⟩ := F.familia_roja e enumera
  exact ⟨S,sub,h.copia,c⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.Familia.copia_roja
