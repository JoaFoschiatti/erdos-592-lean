import Std

/-!
# Reflexión del registro físico de una coordinación

Cada acción física lleva un vértice y la altura asignada al tramo.
Al eliminar al tercer vértice se unen los tramos consecutivos del mismo
vértice tomando el máximo. Las alturas extremas son libres y aquí se
representan con el 4, que no impone una igualdad. La cuenta de dobles es la diferencia entre el total de
marcas de las tres listas proyectadas y las marcas del registro físico.
-/

namespace Particion592.Reflejo

abbrev Actor := Fin 3
abbrev Accion := Actor × Nat
abbrev Diario := List Accion

inductive Reduce : Diario → Diario → Prop where
  | quieto (l : Diario) : Reduce l l
  | unir (p : Diario) (x : Actor) (a b : Nat) (s : Diario) {t : Diario} :
      Reduce (p ++ (x,max a b)::s) t →
      Reduce (p ++ (x,a)::(x,b)::s) t

theorem Reduce.invertir {l t : Diario} (h : Reduce l t) :
    Reduce l.reverse t.reverse := by
  induction h with
  | quieto => exact .quieto _
  | unir p x a b s _ ih =>
    have e : (p ++ (x,max a b)::s).reverse = s.reverse ++ (x,max b a)::p.reverse := by
      simp [Nat.max_comm]
    rw [e] at ih
    have f : (p ++ (x,a)::(x,b)::s).reverse =
        s.reverse ++ (x,b)::(x,a)::p.reverse := by simp
    rw [f]
    exact .unir _ _ _ _ _ ih

def observar (x y : Actor) (l : Diario) :=
  l.filter fun a => decide (a.1=x ∨ a.1=y)

def alterna (x y : Actor) (l : Diario) :=
  ∀ (i : Nat) (h : i < l.length), l[i].1 = if i%2=0 then x else y

/-- El primer tramo y el final de cada actor se pueden leer con cualquier
altura. El resto del registro debe conservar las alturas exactas. -/
inductive Representa : Diario → Diario → Prop where
  | fin : Representa [] []
  | paso {x : Actor} {h r : Nat} {l t : Diario} :
      (r=4 ∨ h=r) → Representa l t → Representa ((x,h)::l) ((x,r)::t)

theorem Representa.unir {a b c d : Diario} (h : Representa a b) (k : Representa c d) :
    Representa (a++c) (b++d) := by
  induction h with
  | fin => exact k
  | paso e _ ih => exact .paso e ih

theorem Representa.invertir {a b : Diario} (h : Representa a b) :
    Representa a.reverse b.reverse := by
  induction h with
  | fin => exact .fin
  | paso e _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.unir (.paso e .fin)

def vista (x y : Actor) (w : List Nat) (s : Diario) : Prop :=
  ∃ l t : Diario, Reduce (observar x y s) l ∧ Representa l t ∧ alterna x y t ∧
    t.map Prod.snd = [4,4] ++ w ++ [4,4]

/-- Un registro sin dos turnos físicos sucesivos del mismo actor. -/
def cambios : Diario → Prop
  | [] => True
  | [_] => True
  | x::y::s => x.1 ≠ y.1 ∧ cambios (y::s)

theorem cambios_anexar {l : Diario} (h : cambios l) (y : Accion)
    (fin : ∀ x t, l=t++[x] → x.1 ≠ y.1) : cambios (l++[y]) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => exact ⟨fin a [] rfl,trivial⟩
    | cons x s =>
      exact ⟨h.1,ih h.2 fun u t e => fin u (a::t) (by rw [e]; rfl)⟩

theorem cambios_invertir {l : Diario} (h : cambios l) : cambios l.reverse := by
  induction l with
  | nil => trivial
  | cons x s ih =>
    rw [List.reverse_cons]
    have hs : cambios s := by
      cases s with
      | nil => trivial
      | cons => exact h.2
    apply cambios_anexar (ih hs)
    intro y t e
    have eq : s = y::t.reverse := by simpa using congrArg List.reverse e
    rw [eq] at h
    exact Ne.symm h.1

theorem alterna_invertir {l : Diario} {x y : Actor} (h : alterna x y l)
    (impar : l.length%2=1) : alterna x y l.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse,h _ _]
  have par : (l.length-1-i)%2 = i%2 := by omega
  rw [par]

theorem vista_invertir {x y : Actor} {w : List Nat} {s : Diario}
    (h : vista x y w s) (hw : w.length%2=1) : vista x y w.reverse s.reverse := by
  obtain ⟨l,t,h1,g,h2,h3⟩ := h
  have n := congrArg List.length h3
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at n
  refine ⟨l.reverse,t.reverse,?_,g.invertir,alterna_invertir h2 (by omega),?_⟩
  · unfold observar at *
    rw [List.filter_reverse]
    exact h1.invertir
  rw [List.map_reverse,h3]
  simp

def coste (w : List Nat) (s : Diario) := 3 * (w.length + 2) - (s.length - 3)

def realizable (w : List Nat) (D : Nat) : Prop :=
  ∃ s : Diario, cambios s ∧ (∀ a ∈ s, 1 ≤ a.2 ∧ a.2 ≤ 3) ∧
    (∀ x y : Actor, x < y → vista x y w s) ∧ coste w s ≤ D

theorem invertir {w : List Nat} {D : Nat} (h : realizable w D) (hw : w.length%2=1) :
    realizable w.reverse D := by
  obtain ⟨s,c,a,g,b⟩ := h
  refine ⟨s.reverse,cambios_invertir c,?_,fun x y l => vista_invertir (g x y l) hw,?_⟩
  · exact fun z hz => a _ (List.mem_reverse.mp hz)
  simpa only [coste,List.length_reverse] using b

theorem simetria {w : List Nat} {D : Nat} (hw : w.length%2=1) :
    realizable w.reverse D ↔ realizable w D := by
  refine ⟨?_,fun h => invertir h hw⟩
  intro h
  simpa using invertir h (by simpa using hw)

end Particion592.Reflejo
#print axioms Particion592.Reflejo.simetria
