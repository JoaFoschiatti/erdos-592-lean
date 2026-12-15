import Etiquetas

/-!
# Orden de las peticiones de una lista épsilon

El grado de una etiqueta t es K-t. Solo la vista que hizo una
selección exclusiva puede repetir el grado vigente. Si dos
peticiones tienen el mismo grado, corresponden al mismo hijo.
-/
namespace Particion592.Etiquetas
variable {K i j a L : Nat} {x y z : List Nat}

def Nivel (K : Nat) (s : List Nat) := s.map fun a => K-a

/-- El primer argumento es el grado de la selección más reciente a la
izquierda, el segundo el de la derecha. Los dos empiezan en K. -/
inductive Agenda : Nat → Nat → List Nat → List Nat → List Nat → Prop where
  | fin (i j : Nat) : Agenda i j [] [] []
  | izq {i j a : Nat} {x y z : List Nat} : 2 ≤ a → (a=i ∧ i<j ∨ a<min i j) → (∀ r ∈ y, r<a) →
      Agenda a j x y z → Agenda i j (a::x) y (a::z)
  | der {i j a : Nat} {x y z : List Nat} : 2 ≤ a → (a=j ∧ j<i ∨ a<min i j) → (∀ r ∈ x, r<a) →
      Agenda i a x y z → Agenda i j x (a::y) (a::z)
  | junto {i j a : Nat} {x y z : List Nat} : 2 ≤ a → a < min i j → Agenda a a x y z →
      Agenda i j (a::x) (a::y) (a::z)

private theorem atendible (u : Union x y z) (h : Creciente z)
    (cota : ∀ r ∈ z, r+2 ≤ K)
    (le : ∀ r ∈ z, i ≤ r ∧ j ≤ r) (l : j ∉ x) (r : i ∉ y) :
    Agenda (K-i) (K-j) (Nivel K x) (Nivel K y) (Nivel K z) := by
  induction u generalizing i j with
  | nil => exact .fin _ _
  | @izq a x y z no u ih =>
    obtain ⟨prim,cre⟩ := List.pairwise_cons.mp h
    obtain ⟨nj,np⟩ := not_or.mp (mt List.mem_cons.mpr l)
    have lim := cota _ List.mem_cons_self
    have ini := le _ List.mem_cons_self
    refine .izq (a:=K-a) (by omega) (by omega) ?_ (ih cre
      (fun _ p => cota _ (List.mem_cons_of_mem a p))
      (fun k p => ⟨prim k p,(le k (List.mem_cons_of_mem a p)).2⟩) np no)
    intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    have w := prim m ((cubre u _).mpr (.inr hm))
    have n : a ≠ m := fun e => no (e.symm ▸ hm)
    change K-m < K-a
    omega
  | @der a x y z no u ih =>
    obtain ⟨prim,cre⟩ := List.pairwise_cons.mp h
    obtain ⟨ni,np⟩ := not_or.mp (mt List.mem_cons.mpr r)
    have lim := cota _ List.mem_cons_self
    have ini := le _ List.mem_cons_self
    refine .der (a:=K-a) (by omega) (by omega) ?_ (ih cre
      (fun _ p => cota _ (List.mem_cons_of_mem a p))
      (fun k p => ⟨(le k (List.mem_cons_of_mem a p)).1,prim k p⟩) no np)
    intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    have w := prim m ((cubre u _).mpr (.inl hm))
    have n : a ≠ m := fun e => no (e.symm ▸ hm)
    change K-m < K-a
    omega
  | @comun a x y z no1 no2 u ih =>
    obtain ⟨prim,cre⟩ := List.pairwise_cons.mp h
    have ni : i ≠ a := fun e => r (List.mem_cons.mpr (.inl e))
    have nj : j ≠ a := fun e => l (List.mem_cons.mpr (.inl e))
    have lim := cota _ List.mem_cons_self
    have ini := le _ List.mem_cons_self
    refine .junto (a:=K-a) (by omega) (by omega) (ih cre
      (fun _ p => cota _ (List.mem_cons_of_mem a p)) (fun k p => ⟨prim k p,prim k p⟩) no1 no2)

theorem calendario (u : Union x y z) (h : Creciente z)
    (c : ∀ r ∈ z, 1≤r ∧ r≤4*L) :
    let K := 4*L+2
    Agenda K K (Nivel K x) (Nivel K y) (Nivel K z) := by
  have hx : 0 ∉ x := fun t => Nat.not_succ_le_zero _ (c _ ((cubre u _).mpr (.inl t))).1
  have hy : 0 ∉ y := fun t => Nat.not_succ_le_zero _ (c _ ((cubre u _).mpr (.inr t))).1
  exact atendible (K:=4*L+2) u h
    (fun _ p => Nat.add_le_add_right (c _ p).2 _) (fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩) hx hy

theorem pedidos {d : Duenos} {r s : Capa L} {x y : List (Fin r.n)} {z t : List (Fin s.n)}
    (a : r.observa d false x) (b : r.observa d true y)
    (c : s.observa d false z) (e : s.observa d true t)
    (iz : ∀ i ∈ r.nombra x, i ∈ s.nombra z)
    (der : ∀ i ∈ s.nombra t, i ∈ r.nombra y) :
    let K := 4*L+2
    ∃ l, Union (r.nombra x) (s.nombra t) l ∧ Creciente l ∧
      Agenda K K (Nivel K (r.nombra x)) (Nivel K (s.nombra t)) (Nivel K l) := by
  obtain ⟨l,h,cre⟩ := dos_testigos a b c e iz der
  refine ⟨l,h,cre,calendario h cre ?_⟩
  intro i hi
  rcases (cubre h _).mp hi with v|v
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp v
    exact cota (r.limite k)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp v
  exact cota (s.limite k)

end Particion592.Etiquetas
#print axioms Particion592.Etiquetas.calendario
#print axioms Particion592.Etiquetas.pedidos
