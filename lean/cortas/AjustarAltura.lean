import DosNiveles

/-!
# Truncar alturas físicas al alfabeto de la palabra

En uno y dos niveles, los testigos del problema ternario se pueden
interpretar en árboles de la altura correspondiente sin subir el coste.
-/
namespace Particion592.Reflejo.Cortas

def recortar (m : Nat) (p : Accion) : Accion := (p.1,min m p.2)

theorem ver (m : Nat) (x y : Actor) (s : Diario) :
    observar x y (s.map (recortar m)) = (observar x y s).map (recortar m) := by
  unfold observar
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons,ih]
    change (if decide (a.1=x ∨ a.1=y) then _ else _) = _
    split <;> rfl

theorem unir {s t : Diario} (m : Nat) (e : Reduce s t) :
    Reduce (s.map (recortar m)) (t.map (recortar m)) := by
  induction e with
  | quieto => exact .quieto _
  | unir p x a b s _ ih =>
    simp only [List.map_append,List.map_cons,recortar] at *
    rw [show min m (max a b) = max (min m a) (min m b) by omega] at ih
    exact .unir _ _ _ _ _ ih

theorem representa {s t : Diario} (m : Nat) (e : Representa s t)
    (a : ∀ p ∈ t, p.2=4 ∨ p.2≤m) : Representa (s.map (recortar m)) t := by
  induction e with
  | fin => exact .fin
  | paso h _ ih =>
    rw [List.map_cons]
    apply Representa.paso
    · have := a _ List.mem_cons_self
      simp only at this
      omega
    · exact ih fun _ he => a _ (List.mem_cons_of_mem _ he)

theorem cambio {s : Diario} (m : Nat) (h : cambios s) : cambios (s.map (recortar m)) := by
  induction s with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      rw [List.map_cons,List.map_cons]
      exact ⟨h.1,ih h.2⟩

theorem validas {s : Diario} {w : List Nat} {m : Nat}
    (a : ∀ k ∈ w, k≤m) {x y : Actor} (h : vista x y w s) :
    vista x y w (s.map (recortar m)) := by
  obtain ⟨l,t,u,r,p,q⟩ := h
  refine ⟨_,t,?_,representa m r ?_,p,q⟩
  · rw [ver]
    exact unir m u
  · intro v hv
    have mem := List.mem_map_of_mem (f:=Prod.snd) hv
    rw [q] at mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
    exact mem.elim (fun h => h.elim Or.inl (fun k => Or.inr (a _ k))) Or.inl

def alNivel (m D : Nat) : Prop :=
  ∀ w : List Nat, (∀ k ∈ w, 1≤k ∧ k≤m) → w.length%2=1 →
    ∃ s : Diario, cambios s ∧ (∀ a ∈ s, 1≤a.2 ∧ a.2≤m) ∧
      (∀ x y : Actor, x<y → vista x y w s) ∧ coste w s ≤ D

theorem corresponde {m D : Nat} {alf : List Nat} (h : 1 ≤ m) (r : m ≤ 3)
    (e : ∀ k, k ∈ alf ↔ 1≤k ∧ k≤m) :
    alNivel m D ↔ Uniforme alf D := by
  constructor
  · intro a w v o
    obtain ⟨s,b,c,d,p⟩ := a w (fun k hk => (e k).mp (v _ hk)) o
    exact ⟨s,b,fun i j => ⟨(c i j).1,Nat.le_trans (c i j).2 r⟩,d,p⟩
  intro a w v o
  obtain ⟨s,b,c,d,p⟩ := a w (fun k hk => (e k).mpr (v _ hk)) o
  refine ⟨_,cambio m b,?_,fun x y l => validas (fun k hk => (v k hk).2) (d x y l),?_⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have := (c _ hz).1
    simp only [recortar]
    omega
  · simpa only [coste,List.length_map] using p

theorem un_nivel (D : Nat) : alNivel 1 D ↔ 2 ≤ D := by
  rw [corresponde (alf:=[1]) (by decide) (by decide) (by intro k; simp;omega),una_letra]

theorem dos_niveles (D : Nat) : alNivel 2 D ↔ 3 ≤ D := by
  rw [corresponde (alf:=[1,2]) (by decide) (by decide) (by intro k; simp;omega),dos_letras]

end Particion592.Reflejo.Cortas
#print Particion592.Reflejo.Cortas.alNivel
#check Particion592.Reflejo.Cortas.un_nivel
#print axioms Particion592.Reflejo.Cortas.un_nivel
#check Particion592.Reflejo.Cortas.dos_niveles
#print axioms Particion592.Reflejo.Cortas.dos_niveles
