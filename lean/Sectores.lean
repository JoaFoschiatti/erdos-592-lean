import Interiores

/-!
# Sectores de la ejecución exterior

Cada sector alterna exactamente dos actores. Al borrar uno de ellos,
las acciones del otro se funden en un solo tramo.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

variable {i j k : Actor} {x y : List ℕ} {s t u v : Diario}

def sector (i j : Actor) : List ℕ → List ℕ → Diario
  | a::x,b::y => (i,a)::(j,b)::sector i j x y
  | _,_ => []

def sucesivas (i : Actor) (x : List ℕ) : Diario := x.map (fun h => (i,h))

theorem reducir_anexar (h : Reduce s t) (u : Diario) : Reduce (s++u) (t++u) := by
  induction h with
  | quieto => exact .quieto _
  | unir p x a b s _ ih =>
    rw [List.append_assoc,List.cons_append,List.cons_append]
    apply Reduce.unir
    simpa only [List.append_assoc,List.cons_append] using ih

theorem reducir_previo (p : Diario) (h : Reduce s t) : Reduce (p++s) (p++t) := by
  induction p with
  | nil => exact h
  | cons a _ ih => exact ih.inicio _

theorem reducir_trans (h : Reduce s t) (g : Reduce t u) : Reduce s u := by
  induction h with
  | quieto => exact g
  | unir _ _ _ _ _ _ ih => exact .unir _ _ _ _ _ (ih g)

theorem reducir_juntos (h : Reduce s t) (g : Reduce u v) : Reduce (s++u) (t++v) :=
  reducir_trans (reducir_anexar h _) (reducir_previo _ g)

theorem sucesivas_unir (i : Actor) {x : List ℕ} (e : x≠[]) :
    ∃ h, Reduce (sucesivas i x) [(i,h)] := by
  induction x with
  | nil => contradiction
  | cons a x ih =>
    by_cases q : x=[]
    · subst x;exact ⟨_,.quieto _⟩
    obtain ⟨b,h⟩ := ih q
    exact ⟨max a b,reducir_trans (h.inicio (i,a)) (.unir [] i a b [] (.quieto _))⟩

theorem sector_propio (i j : Actor) (x y : List Nat) :
    observar i j (sector i j x y) = sector i j x y := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp [sector,observar] at ih ⊢; exact ih y

theorem sector_izq (e : x.length=y.length) (ne : j≠i) (nk : j≠k) :
    observar i k (sector i j x y) = sucesivas i x := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      have h := ih (y:=y) (Nat.succ.inj e)
      simp [sector,sucesivas,observar,ne,nk] at h ⊢
      exact h

theorem sector_der (e : x.length=y.length) (ne : i≠j) (nk : i≠k) :
    observar j k (sector i j x y) = sucesivas j y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      have h := ih (y:=y) (Nat.succ.inj e)
      simp [sector,sucesivas,observar,ne,nk] at h ⊢
      exact h

theorem sector_largo (i j : Actor) (e : x.length=y.length) :
    (sector i j x y).length=2*x.length := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      rw [sector,List.length_cons,List.length_cons,List.length_cons,ih (Nat.succ.inj e)]
      omega

theorem sector_apto (i j : Actor) (u : Ternaria x) (v : Ternaria y) :
    Reflejo.Rango (sector i j x y) := by
  induction x generalizing y with
  | nil => simp [Reflejo.Rango,sector]
  | cons a x ih =>
    cases y with
    | nil => simp [Reflejo.Rango,sector]
    | cons b y =>
      obtain ⟨e,u⟩ := List.forall_mem_cons.mp u
      obtain ⟨d,v⟩ := List.forall_mem_cons.mp v
      exact List.forall_mem_cons.mpr ⟨e,List.forall_mem_cons.mpr ⟨d,ih u v⟩⟩

theorem sigue_alternando {s : Diario} (a : Accion) (h : alterna i j s) (e : a.1=j) :
    alterna j i (a::s) := by
  intro m hm
  cases m with
  | zero => exact e
  | succ m =>
    rw [List.getElem_cons_succ,h m (Nat.lt_of_succ_lt_succ hm)]
    split <;> split <;> first | rfl | omega

theorem sector_alterna (i j : Actor) (e : x.length=y.length) : alterna i j (sector i j x y) := by
  induction x generalizing y with
  | nil => exact fun m h => (Nat.not_lt_zero _ h).elim
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      exact sigue_alternando _ (sigue_alternando _ (ih (Nat.succ.inj e)) rfl) rfl

theorem sector_medidas (d : i≠j) (e : x.length=y.length) :
    medidas i (sector i j x y)=x ∧ medidas j (sector i j x y)=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      obtain ⟨u,w⟩ := ih (Nat.succ.inj e)
      have g : cabezaDe (sector i j x y) ≠ some j := by
        cases x <;> cases y <;> simp [cabezaDe,sector,d]
      have z : cabezaDe ((j,b)::sector i j x y)=some j := rfl
      simp only [sector,medidas,u,w,z,ite_eq_right g,d,d.symm,↓reduceIte,Option.some.injEq,and_self]

theorem sector_ultimo (i j : Actor) (e : x.length=y.length) (a b : ℕ) :
    sector i j (x++[a]) (y++[b])=sector i j x y ++ [(i,a),(j,b)] := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons u x ih =>
    cases y with
    | nil => contradiction
    | cons v y =>
      simp only [List.cons_append,sector,ih (Nat.succ.inj e)]

theorem sector_girar (i j : Actor) (e : x.length=y.length) (a b : ℕ) :
    (i,a)::(sector j i y x ++ [(j,b)])=sector i j (a::x) (y++[b]) := by
  induction y generalizing x a with
  | nil => cases x with
    | nil => rfl
    | cons => contradiction
  | cons v y ih =>
    cases x with
    | nil => contradiction
    | cons u x =>
      rw [sector,List.cons_append,List.cons_append,List.cons_append,sector]
      exact congrArg ((i,a)::·) (congrArg ((j,v)::·) (ih (Nat.succ.inj e) u))

theorem observar_append (i j : Actor) (s t : Diario) :
    observar i j (s++t) = observar i j s ++ observar i j t := by simp [observar]

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.sector_medidas
