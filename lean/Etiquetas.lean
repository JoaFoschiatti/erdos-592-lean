import Std

/-!
# Etiquetas de los hijos del árbol común

Cada serie de simples ocupa un único entero par. Para una doble
se reserva también el impar siguiente. La envolvente de las marcas
de un nodo suministra una etiqueta para sus dos posibles vistas.
-/
namespace Particion592.Etiquetas

/-- none designa una marca doble, some b una serie privada de la vista b. -/
abbrev Duenos := Nat → Option Bool

def ve (d : Duenos) (i : Nat) (b : Bool) := d i = none ∨ d i = some b
def ultimo (d : Duenos) (i : Nat) := 2*i + if d i = none then 1 else 0

structure Banda where
  izq : Nat
  der : Nat
  orden : izq ≤ der

def Banda.etiqueta (p : Banda) := 1+p.izq+p.der

def Banda.incluye (p : Banda) (d : Duenos) (i : Nat) :=
  p.izq ≤ 2*i ∧ ultimo d i ≤ p.der

def Banda.visible (p : Banda) (d : Duenos) (b : Bool) :=
  ∃ i, p.incluye d i ∧ ve d i b

variable {p q : Banda} {i j L : Nat} {d : Duenos} {b c : Bool}

theorem cota (h : p.der < 2*L) : 1 ≤ p.etiqueta ∧ p.etiqueta ≤ 4*L := by
  have := p.orden
  unfold Banda.etiqueta; omega

theorem sube (o : p.der ≤ q.izq) : p.etiqueta ≤ q.etiqueta := by
  have := p.orden
  have := q.orden
  unfold Banda.etiqueta; omega

theorem empate (o : p.der ≤ q.izq) (e : p.etiqueta=q.etiqueta)
    (a : p.incluye d i) (z : q.incluye d j) : i=j ∧ d i≠none ∧ p=q := by
  have := p.orden
  have := q.orden
  have v : 2*j ≤ ultimo d j := Nat.le_add_right _ _
  have u : 2*i ≤ ultimo d i := Nat.le_add_right _ _
  unfold Banda.etiqueta at e
  unfold Banda.incluye at a z
  refine ⟨by omega,?_,?_⟩
  · intro h
    simp only [ultimo,h,↓reduceIte] at a
    omega
  cases p;cases q
  simp only [Banda.mk.injEq]
  all_goals simp only at *
  omega

theorem misma_vista (o : p.der ≤ q.izq) (e : p.etiqueta=q.etiqueta)
    (a : p.visible d b) (z : q.visible d c) : b=c := by
  obtain ⟨i,hi,vi⟩ := a
  obtain ⟨j,hj,vj⟩ := z
  obtain ⟨rfl,h,_⟩ := empate o e hi hj
  exact Option.some.inj ((vi.resolve_left h).symm.trans (vj.resolve_left h))

theorem orden_estricto (o : p.der ≤ q.izq) (a : p.visible d b)
    (z : q.visible d c) (bc : b≠c) : p.etiqueta < q.etiqueta :=
  Nat.lt_of_le_of_ne (sube o) (fun k => bc (misma_vista o k a z))

/-- Capa de nodos numerados de izquierda a derecha. Se incluyen solo
los nodos que llevan alguna de las marcas del testigo. -/
structure Capa (L : Nat) where
  n : Nat
  banda : Fin n → Banda
  limite : ∀ i, (banda i).der < 2*L
  separa : ∀ i j, i<j → (banda i).der ≤ (banda j).izq

theorem Capa.unico (r : Capa L) (x y : Fin r.n)
    (a : (r.banda x).visible d false) (z : (r.banda y).visible d true)
    (e : (r.banda x).etiqueta=(r.banda y).etiqueta) : x=y := by
  rcases show x<y ∨ x=y ∨ y<x by omega with t|t|t
  · have := orden_estricto (r.separa _ _ t) a z (by decide)
    omega
  · exact t
  have := orden_estricto (r.separa _ _ t) z a (by decide)
  omega

/-- Las etiquetas repetidas en una vista deben ser ajenas a la otra. -/
def Ajusta (x y : List Nat) :=
  x.Pairwise fun a b => a ≤ b ∧ (a=b → a ∉ y)

inductive Union : List Nat → List Nat → List Nat → Prop where
  | nil : Union [] [] []
  | izq {a x y z} : a ∉ y → Union x y z → Union (a::x) y (a::z)
  | der {a x y z} : a ∉ x → Union x y z → Union x (a::y) (a::z)
  | comun {a x y z} : a ∉ x → a ∉ y → Union x y z → Union (a::x) (a::y) (a::z)

variable {x y z t : List Nat} {a : Nat}

theorem Ajusta.restringir (h : Ajusta x y) (u : ∀ i ∈ t, i ∈ y) : Ajusta x t :=
  List.Pairwise.imp (fun h => ⟨h.1,fun e b => h.2 e (u _ b)⟩) h

theorem Ajusta.primero (h : Ajusta (a::x) y) : ∀ i ∈ a::x, a ≤ i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact Nat.le_refl _
  exact ((List.pairwise_cons.mp h).1 i hi).1

theorem Ajusta.solo (h : Ajusta (a::x) y) (u : a ∈ y) : a ∉ x :=
  fun v => ((List.pairwise_cons.mp h).1 a v).2 rfl u

def Creciente (x : List Nat) := x.Pairwise (· ≤ ·)

theorem cubre (c : Union x y z) : ∀ i, i ∈ z ↔ i ∈ x ∨ i ∈ y := by
  induction c with
  | nil => simp
  | izq _ _ ih => simp only [List.mem_cons,ih];intro i;grind
  | der _ _ ih => simp only [List.mem_cons,ih];intro i;grind
  | comun _ _ _ ih => simp only [List.mem_cons,ih];intro i;grind

private theorem al_frente {i : Nat} (h : Union x y z) (s : Creciente z)
    (p : ∀ a ∈ x, i≤a) (q : ∀ a ∈ y, i≤a) : Creciente (i::z) := by
  apply List.pairwise_cons.mpr
  exact ⟨fun a ha => ((cubre h a).mp ha).elim (p a) (q a),s⟩

theorem intercalar (x y : List Nat) (s : Ajusta x y) (t : Ajusta y x) :
    ∃ z, Union x y z ∧ Creciente z := by
  match x,y with
  | [],[] => exact ⟨[],.nil,(.nil)⟩
  | a::x,[] =>
    obtain ⟨z,h,b⟩ := intercalar x [] (List.pairwise_cons.mp s).2 (.nil)
    exact ⟨a::z,.izq (by simp) h,al_frente h b
      (fun _ u => (Ajusta.primero s) _ (List.mem_cons_of_mem a u)) (by simp)⟩
  | [],a::y =>
    obtain ⟨z,h,b⟩ := intercalar [] y (.nil) (List.pairwise_cons.mp t).2
    exact ⟨a::z,.der (by simp) h,al_frente h b (by simp)
      (fun _ u => (Ajusta.primero t) _ (List.mem_cons_of_mem a u))⟩
  | a::x,c::y =>
    rcases Nat.lt_trichotomy a c with l|rfl|l
    · obtain ⟨z,h,b⟩ := intercalar x (c::y) (List.pairwise_cons.mp s).2
        (Ajusta.restringir t (fun _ e => List.mem_cons_of_mem a e))
      exact ⟨a::z,.izq (fun e => (Nat.not_le.mpr l) (Ajusta.primero t _ e)) h,al_frente h b
        (fun _ u => (Ajusta.primero s) _ (List.mem_cons_of_mem a u))
        (fun _ e => Nat.le_trans (Nat.le_of_lt l) (Ajusta.primero t _ e))⟩
    · have a1 := Ajusta.solo s List.mem_cons_self
      have a2 := Ajusta.solo t List.mem_cons_self
      obtain ⟨z,h,b⟩ := intercalar x y
        (Ajusta.restringir (List.pairwise_cons.mp s).2 (fun _ e => List.mem_cons_of_mem a e))
        (Ajusta.restringir (List.pairwise_cons.mp t).2 (fun _ e => List.mem_cons_of_mem a e))
      exact ⟨a::z,.comun a1 a2 h,al_frente h b
        (fun _ u => (Ajusta.primero s) _ (List.mem_cons_of_mem a u))
        (fun _ u => (Ajusta.primero t) _ (List.mem_cons_of_mem a u))⟩
    · obtain ⟨z,h,b⟩ := intercalar (a::x) y
        (Ajusta.restringir s (fun _ e => List.mem_cons_of_mem c e)) (List.pairwise_cons.mp t).2
      exact ⟨c::z,.der (fun e => (Nat.not_le.mpr l) (Ajusta.primero s _ e)) h,al_frente h b
        (fun _ e => Nat.le_trans (Nat.le_of_lt l) (Ajusta.primero s _ e))
        (fun _ u => (Ajusta.primero t) _ (List.mem_cons_of_mem c u))⟩
termination_by x.length + y.length
decreasing_by all_goals simp <;> omega

end Particion592.Etiquetas
#print axioms Particion592.Etiquetas.Capa.unico
#print axioms Particion592.Etiquetas.intercalar

namespace Particion592.Etiquetas

variable {L : Nat} {d : Duenos} {b c : Bool}
variable {r : Capa L} {x y : List (Fin r.n)}

def Capa.observa (r : Capa L) (d : Duenos) (b : Bool) (x : List (Fin r.n)) :=
  x.Pairwise (· < ·) ∧ ∀ i ∈ x, (r.banda i).visible d b

def Capa.nombra (r : Capa L) (x : List (Fin r.n)) :=
  x.map fun i => (r.banda i).etiqueta

theorem Capa.iguales (r : Capa L) {i j : Fin r.n}
    (a : (r.banda i).visible d b) (z : (r.banda j).visible d c) (bc : b≠c)
    (e : (r.banda i).etiqueta=(r.banda j).etiqueta) : i=j := by
  cases b <;> cases c
  · exact (bc rfl).elim
  · exact r.unico i j a z e
  · exact (r.unico j i z a e.symm).symm
  · exact (bc rfl).elim

theorem ajustan (u : r.observa d b x) (v : r.observa d c y) (bc : b≠c) :
    Ajusta (r.nombra x) (r.nombra y) := by
  unfold Ajusta Capa.nombra
  rw [List.pairwise_map]
  have h (t : List (Fin r.n)) (h1 : t.Pairwise (· < ·)) (h2 : ∀ i ∈ t, i ∈ x) :
      t.Pairwise (fun i j => (r.banda i).etiqueta ≤ (r.banda j).etiqueta ∧
        ((r.banda i).etiqueta = (r.banda j).etiqueta → (r.banda i).etiqueta ∉ r.nombra y)) := by
    induction t with
    | nil => exact .nil
    | cons i t ih =>
      obtain ⟨a,t0⟩ := List.pairwise_cons.mp h1
      refine List.pairwise_cons.mpr ⟨?_,ih t0 (fun _ l => h2 _ (List.mem_cons_of_mem i l))⟩
      intro j hj
      have lt := a j hj
      refine ⟨sube (r.separa _ _ lt),?_⟩
      intro eq h
      obtain ⟨k,hk,ek⟩ := List.mem_map.mp h
      have e1 := r.iguales (u.2 i (h2 _ List.mem_cons_self)) (v.2 k hk) bc ek.symm
      have e2 := r.iguales (u.2 j (h2 _ (List.mem_cons_of_mem i hj)))
        (v.2 k hk) bc (ek.trans eq).symm
      omega
  exact h x u.1 (fun _ t => t)

/-- Si dos testigos independientes tienen los mismos conjuntos de
etiquetas visibles, la primera vista de uno se puede combinar con la
segunda del otro. No se pide que concuerden las multiplicidades. -/
theorem dos_testigos {r s : Capa L} {x y : List (Fin r.n)} {z t : List (Fin s.n)}
    (a : r.observa d false x) (b : r.observa d true y)
    (c : s.observa d false z) (e : s.observa d true t)
    (iz : ∀ i ∈ r.nombra x, i ∈ s.nombra z)
    (der : ∀ i ∈ s.nombra t, i ∈ r.nombra y) :
    ∃ l, Union (r.nombra x) (s.nombra t) l ∧ Creciente l :=
  intercalar _ _ (Ajusta.restringir (ajustan a b (by decide)) der)
    (Ajusta.restringir (ajustan e c (by decide)) iz)

end Particion592.Etiquetas
#check Particion592.Etiquetas.dos_testigos
#print axioms Particion592.Etiquetas.dos_testigos
