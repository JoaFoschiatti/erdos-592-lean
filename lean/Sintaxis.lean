import Pautas

/-!
# Cuándo dos descripciones se pueden reunir en el mismo vértice

El criterio es sintáctico. Depende de las señales y de los hijos,
independientemente de las elecciones de enteros y ultrafiltros.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Reflejo

abbrev Compatible (G : Type) := Actor → Actor → Actor → G → G → Prop

inductive Juntas {G : Type} (Z : G → Banda) (C : Compatible G) (i a b : Actor) :
    List (Casilla G) → List (Casilla G) → Prop where
  | nil : Juntas Z C i a b [] []
  | saltar {l t} : Juntas Z C i a b l t → Juntas Z C i a b (none::l) (none::t)
  | izq {g l t} : Exclusiva i a b (Z g) → Precede (Z g) (region Z t) →
      Juntas Z C i a b l t → Juntas Z C i a b (varias g::l) (none::t)
  | der {g l t} : Exclusiva i b a (Z g) → Precede (Z g) (region Z l) →
      Juntas Z C i a b l t → Juntas Z C i a b (none::l) (varias g::t)
  | ambos {g u l t} : C i a b g u → Precede (Z g) (region Z t) → Precede (Z u) (region Z l) →
      Juntas Z C i a b l t → Juntas Z C i a b (sola g::l) (sola u::t)

def se_juntan {G : Type} (Z : G → Banda) (C : Compatible G) (n : ℕ) :
    Compatible (Pauta G n) := fun i a b l t => Juntas Z C i a b l.val t.val

structure Realiza {G M A : Type} (μ : Ultrafilter A) (p : Aux A (Option M)) (D : G → Adorno M)
    (Z : G → Banda) (C : Compatible G) (F : G → Rama A) : Prop extends Traduce μ p D F where
  sitio : ∀ g, (F g).zona=Z g
  buena : ∀ g, (F g).valida μ
  junta : ∀ {i a b g u}, C i a b g u → Afin i a b μ (F g) (F u)

variable {G M A : Type} {μ : Ultrafilter A} {p : Aux A (Option M)}
  {D : G → Adorno M} {Z : G → Banda} {C : Compatible G} {F : G → Rama A}
  {i a b : Actor} {l t : List (Casilla G)} {j k : List G} {m n : ℕ}
  {x y : Rama A} {s u : List (Rama A)}

theorem Juntas.longitud (h : Juntas Z C i a b l t) : l.length=t.length := by
  induction h with
  | nil => rfl
  | saltar _ ih | izq _ _ _ ih | der _ _ _ ih | ambos _ _ _ _ ih =>
    exact congrArg Nat.succ ih

theorem zona_agregar {R : Banda} (h : zona s ⊆ R) (q : x.zona ⊆ R) (m : ℕ) :
    zona (List.replicate m x ++ s) ⊆ R := by
  induction m with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact zona_cons.mpr ⟨q,ih⟩

theorem Realiza.acotada (e : Realiza μ p D Z C F) (h : j ∈ permite l) :
    zona (j.map F) ⊆ region Z l := by
  induction l generalizing j with
  | nil =>
    change j ∈ ({[]} : Set (List G)) at h
    rw [mem_singleton_iff] at h
    subst j;exact Subset.rfl
  | cons c l ih =>
    cases c with
    | none => exact ih h
    | some c =>
      obtain ⟨v,g⟩ := c
      cases v
      · obtain ⟨j,h,rfl⟩ := h
        rw [List.map_cons,zona,region,e.sitio]
        exact union_subset_union_right _ (ih h)
      obtain ⟨j,h,n,rfl⟩ := h
      rw [List.map_append,List.map_replicate,region]
      exact zona_agregar ((ih h).trans subset_union_right) (by rw [e.sitio];exact subset_union_left) _

theorem Realiza.todas (e : Realiza μ p D Z C F) (j : List G) : correcta μ (j.map F) := by
  intro u hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  exact e.buena _

def Cosen (i a b : Actor) (μ : Ultrafilter A) (s t : List (Rama A)) :=
  ∃ p q, Alinea i a b μ s t p q

theorem Cosen.izq (z : Cosen i a b μ s u) (v : x.valida μ) (g : Exclusiva i a b x.zona)
    (h : Precede x.zona (zona u)) (m : ℕ) : Cosen i a b μ (List.replicate m x ++ s) u := by
  induction m with
  | zero => exact z
  | succ k ih =>
    obtain ⟨_,_,e⟩ := ih
    rw [List.replicate_succ,List.cons_append]
    exact ⟨_,_,.izq v g h e⟩

theorem Cosen.der (z : Cosen i a b μ s u) (v : y.valida μ) (g : Exclusiva i b a y.zona)
    (h : Precede y.zona (zona s)) (m : ℕ) : Cosen i a b μ s (List.replicate m y ++ u) := by
  induction m with
  | zero => exact z
  | succ k ih =>
    obtain ⟨_,_,e⟩ := ih
    rw [List.replicate_succ,List.cons_append]
    exact ⟨_,_,.der v g h e⟩

theorem Realiza.alinea (e : Realiza μ p D Z C F) (h : Juntas Z C i a b l t)
    (iz : j ∈ permite l) (de : k ∈ permite t) :
    Cosen i a b μ (j.map F) (k.map F) := by
  induction h generalizing j k with
  | nil =>
    have a : j=[] := iz
    have b : k=[] := de
    subst j k
    exact ⟨_,_,.nil⟩
  | saltar _ ih => exact ih iz de
  | @izq g l t ex prec _ ih =>
    obtain ⟨j,r,n,rfl⟩ := iz
    rw [List.map_append,List.map_replicate]
    apply (ih r de).izq (e.buena _)
    · rwa [e.sitio]
    rw [e.sitio]
    exact prec.restringir Subset.rfl (e.acotada (l:=t) de)
  | @der g l t ex prec _ ih =>
    obtain ⟨k,r,n,rfl⟩ := de
    rw [List.map_append,List.map_replicate]
    apply (ih iz r).der (e.buena _)
    · rwa [e.sitio]
    rw [e.sitio]
    exact prec.restringir Subset.rfl (e.acotada (l:=l) iz)
  | @ambos g u l t x pr ps _ ih =>
    obtain ⟨j,r,rfl⟩ := iz
    obtain ⟨k,s,rfl⟩ := de
    obtain ⟨_,_,w⟩ := ih r s
    refine ⟨_,_,.ambas (e.junta x) ?_ ?_ w⟩
    · rw [e.sitio]
      exact pr.restringir Subset.rfl (e.acotada s)
    rw [e.sitio]
    exact ps.restringir Subset.rfl (e.acotada r)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Realiza.alinea
