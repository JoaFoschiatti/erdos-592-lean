import KMinTestigo

/-!
# Un registro explícito con quince dobles

La palabra tiene 141 letras. Para comprobar la cota superior en este
ejemplo solo se lee una lista de 417 acciones, sin invocar la cobertura
universal ni los otros programas.
-/
namespace Particion592.Reflejo.Minimo

def acciones : Diario := [
  (0,3),(1,3),(0,1),(1,2),(0,1),(1,2),(0,2),(1,1),(0,1),(1,2),(0,2),(1,1),(0,2),(1,1),
  (0,1),(1,2),(0,1),(1,2),(0,1),(1,1),(0,1),(1,3),(0,1),(1,1),(0,1),(1,2),(0,1),(1,1),
  (0,1),(1,2),(0,2),(1,1),(0,1),(1,1),(0,1),(1,2),(0,1),(1,1),(0,2),(1,2),(0,1),(1,1),
  (0,2),(1,1),(0,1),(1,1),(0,3),(1,1),(0,2),(1,1),(0,3),(1,1),(0,1),(1,1),(0,2),(1,1),
  (0,1),(1,2),(0,1),(1,2),(0,1),(1,1),(0,3),(1,1),(0,1),(1,1),(0,3),(2,3),(0,1),(2,2),
  (0,1),(2,2),(0,2),(2,1),(0,1),(2,2),(0,2),(2,1),(0,2),(2,1),(0,1),(2,2),(0,1),(2,2),
  (0,1),(2,1),(0,1),(2,3),(0,1),(2,1),(0,1),(2,2),(0,1),(2,1),(0,1),(2,2),(0,2),(2,1),
  (0,1),(2,1),(0,1),(2,2),(0,1),(2,1),(0,2),(2,2),(0,1),(2,1),(0,2),(2,1),(0,1),(2,1),
  (0,3),(2,1),(0,2),(2,1),(0,3),(2,1),(0,1),(2,1),(0,2),(2,1),(0,1),(2,2),(0,1),(2,2),
  (0,1),(2,1),(0,3),(2,1),(0,1),(2,1),(0,3),(2,1),(0,1),(2,1),(0,2),(2,1),(0,1),(2,2),
  (0,1),(2,1),(0,1),(2,1),(0,2),(2,1),(0,1),(2,1),(0,2),(2,1),(0,1),(2,2),(0,1),(2,1),
  (0,1),(2,2),(0,1),(2,1),(0,1),(2,3),(0,1),(2,2),(0,1),(2,1),(0,1),(2,3),(0,1),(2,1),
  (0,1),(2,2),(0,1),(2,1),(0,2),(2,1),(0,2),(2,1),(0,1),(2,2),(0,1),(2,1),(0,1),(2,3),
  (0,1),(2,2),(0,1),(2,1),(0,1),(2,3),(1,1),(2,2),(1,1),(2,2),(0,1),(2,1),(0,1),(1,1),
  (0,2),(1,1),(0,1),(1,2),(0,1),(1,1),(0,1),(1,1),(0,2),(1,1),(0,1),(1,1),(0,2),(2,1),
  (0,2),(1,1),(0,1),(1,1),(2,2),(1,2),(2,1),(1,2),(2,1),(1,1),(2,2),(1,1),(2,2),(1,1),
  (2,1),(1,1),(2,3),(1,1),(2,1),(1,1),(2,2),(1,1),(2,1),(1,1),(2,2),(1,2),(2,1),(1,1),
  (2,1),(1,1),(2,2),(1,1),(2,1),(1,2),(2,2),(1,1),(2,1),(1,2),(2,1),(1,1),(2,1),(1,2),
  (0,1),(1,1),(0,1),(1,2),(0,1),(1,1),(0,1),(1,3),(0,1),(1,2),(0,1),(1,1),(0,1),(2,1),
  (0,1),(2,1),(1,2),(2,1),(1,3),(2,1),(1,1),(2,1),(1,2),(2,1),(1,1),(2,2),(1,1),(2,2),
  (1,1),(2,1),(1,3),(2,1),(1,1),(2,1),(1,3),(2,1),(1,1),(2,1),(1,2),(2,1),(1,1),(2,2),
  (1,1),(2,1),(1,1),(2,1),(1,2),(2,1),(1,1),(2,1),(1,2),(2,1),(1,1),(2,2),(1,1),(2,1),
  (1,1),(2,2),(1,1),(2,1),(1,1),(0,1),(1,1),(0,1),(2,1),(0,1),(2,3),(1,1),(2,2),(1,1),
  (2,1),(1,1),(2,3),(1,1),(2,1),(1,1),(2,2),(1,1),(2,1),(1,2),(2,1),(1,2),(2,1),(1,1),
  (2,2),(1,1),(2,1),(1,1),(2,3),(1,1),(2,2),(1,1),(2,1),(1,1),(2,3),(1,1),(2,1),(1,2),
  (2,1),(1,2),(2,3),(1,1),(2,1),(1,1),(2,2),(1,1),(2,1),(1,1),(2,3),(1,1),(2,1),(1,2),
  (2,1),(1,2),(2,1),(1,1),(0,1),(1,1),(0,1),(2,1),(0,2),(2,1),(0,2),(2,1),(0,1),(2,3),
  (0,2),(1,1),(0,2),(1,1),(0,1),(1,2),(0,1),(1,1),(0,1),(1,3),(0,1),(1,2),(0,1),(1,1),
  (0,1),(1,3),(0,1),(1,1),(0,2),(1,1),(0,2),(1,3),(0,1),(1,1),(0,1),(1,2),(0,1),(1,1),
  (0,1),(1,3),(0,1),(1,1),(0,2),(1,1),(0,2),(1,1),(0,1),(1,3),(0,3)]

private def lista : Actor → Actor → List Nat → Diario
  | _,_,[] => []
  | x,y,h::t => (x,h)::lista y x t

private theorem etiquetas (x y : Actor) (w : List Nat) :
    alterna x y (lista x y w) ∧ (lista x y w).map Prod.snd=w := by
  induction w generalizing x y with
  | nil => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | cons r t ih =>
    obtain ⟨a,b⟩ := ih y x
    rw [lista]
    refine ⟨?_,by rw [List.map_cons,b]⟩
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.getElem_cons_succ,a n (Nat.lt_of_succ_lt_succ hn)]
      split <;> split <;> first | rfl | omega

private def lectura : Actor → Actor → Nat → Diario → List Nat → Bool
  | _,_,u,[],[] => u==0
  | x,y,u,(z,h)::s,r::w =>
    if z=x then
      if s.head?.map Prod.fst=some x then
        0<h && lectura x y (max u h) s (r::w)
      else
        (r==4 || max u h == r) && lectura y x 0 s w
    else false
  | _,_,_,[],_::_ => false
  | _,_,_,_::_,[] => false
termination_by structural _ _ _ s _ => s

private theorem valida {x y : Actor} {s : Diario} {u : Nat} {w : List Nat}
    (h : lectura x y u s w) : LeePar u s (lista x y w) := by
  induction s generalizing x y w u with
  | nil =>
    cases w with
    | nil =>
      have g : u=0 := eq_of_beq (by rw [lectura] at h; exact h)
      subst u
      exact .fin
    | cons => rw [lectura] at h;contradiction
  | cons a s ih =>
    obtain ⟨z,f⟩ := a
    cases w with
    | nil => rw [lectura] at h;contradiction
    | cons r w =>
      rw [lectura] at h
      split at h
      · next t =>
        subst z
        split at h
        · obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
          exact .sigue (of_decide_eq_true p) (ih q)
        obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
        simp only [Bool.or_eq_true,beq_iff_eq] at p
        exact .cierra p (ih q)
      contradiction

private theorem proyecto {x y : Actor}
    (h : lectura x y 0 (observar x y acciones) (conBordes ejemplo)) :
    vista x y ejemplo acciones :=
  (valida h).vista (etiquetas x y _).1 (etiquetas x y _).2

private def distintos : Diario → Bool
  | [] => true
  | [_] => true
  | x::y::s => x.1 != y.1 && distintos (y::s)

private theorem cambian {s : Diario} (e : distintos s) : cambios s := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    cases s with
    | nil => trivial
    | cons b s =>
      rw [distintos] at e
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
      exact ⟨by simpa using u,ih v⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

private theorem uno : vista 0 1 ejemplo acciones := proyecto (by decide +kernel)
private theorem dos : vista 0 2 ejemplo acciones := proyecto (by decide +kernel)
private theorem tres : vista 1 2 ejemplo acciones := proyecto (by decide +kernel)

theorem posible : realizable ejemplo 15 := by
  refine ⟨acciones,cambian (by decide +kernel),?_,?_,by decide +kernel⟩
  · have g : acciones.all (fun a => decide (1≤a.2 ∧ a.2≤3)) = true := by decide +kernel
    exact fun _ e => of_decide_eq_true (List.all_eq_true.mp g _ e)
  intro x y e
  have t : ∀ x y : Actor, x<y → (x=0 ∧ y=1) ∨ (x=0 ∧ y=2) ∨ (x=1 ∧ y=2) := by decide
  rcases t x y e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact uno
  · exact dos
  exact tres

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.posible
