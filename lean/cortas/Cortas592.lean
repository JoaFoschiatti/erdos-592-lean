import KMinCubos
import DatosCortos

/-!
# Mínimos independientes de los certificados largos

Las dos direcciones se comprueban en el núcleo de Lean a partir de los
datos de DatosCortos. La demostración admite todas las alturas de 1 a 3
incluso en los ejemplos que solo requieren los primeros niveles.
-/
namespace Particion592.Reflejo.Cortas
open Particion592.Reflejo.Minimo
set_option maxHeartbeats 0
set_option maxRecDepth 65536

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


private def traza (w : List Nat) (s : Diario) (d : Nat) :=
  distintos s && s.all (fun a => decide (1≤a.2 ∧ a.2≤3)) &&
    lectura 0 1 0 (observar 0 1 s) (conBordes w) &&
    lectura 0 2 0 (observar 0 2 s) (conBordes w) &&
    lectura 1 2 0 (observar 1 2 s) (conBordes w) && decide (coste w s ≤ d)

private theorem existe {w : List Nat} {s : Diario} {d : Nat} (h : traza w s d) :
    realizable w d := by
  simp only [traza,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨p,l⟩,x⟩,y⟩,z⟩,q⟩ := h
  refine ⟨s,cambian p,fun _ e => of_decide_eq_true (List.all_eq_true.mp l _ e),?_,q⟩
  intro i j u
  have t : ∀ a b : Actor, a<b → (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=2) := by decide
  rcases t i j u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (valida x).vista (etiquetas _ _ _).1 (etiquetas _ _ _).2
  · exact (valida y).vista (etiquetas _ _ _).1 (etiquetas _ _ _).2
  exact (valida z).vista (etiquetas _ _ _).1 (etiquetas _ _ _).2

private theorem criterio {w : List Nat} {d N t D : Nat} {l : List Nat} {s : Diario}
    (hd : d ≤ 4) (tam : 2*(conBordes w).length < N) (ad : N≤2^t)
    (p : Completo (conBordes w) N t l) (ini : lee N l 0 0 0 = d+3)
    (fin : let b := 2*(conBordes w).length; lee N l b b b = 0)
    (h : traza w s d) : realizable w D ↔ d ≤ D := by
  constructor
  · rintro ⟨u,cam,ran,v,q⟩
    have g := cota (obtener tam ad p) cam ran (al_inicio (v 0 1 (by decide)) ran)
      (al_inicio (v 0 2 (by decide)) ran) (al_inicio (v 1 2 (by decide)) ran)
    dsimp only at fin
    rw [fin,ini] at g
    simp only [conBordes,List.length_append,List.length_cons,List.length_nil] at g
    unfold coste at q
    omega
  · intro le
    obtain ⟨a,b,c,e,f⟩ := existe h
    exact ⟨a,b,c,e,Nat.le_trans f le⟩

theorem ejemplo2 (D : Nat) : realizable [1] D ↔ 2 ≤ D := by
  exact criterio (d:=2) (N:=11) (t:=4) (l:=datos2) (s:=acciones2)
    (by decide) (by decide) (by decide) (by unfold Completo; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ejemplo3 (D : Nat) : realizable [1,1,2,1,1] D ↔ 3 ≤ D := by
  exact criterio (d:=3) (N:=19) (t:=5) (l:=datos3) (s:=acciones3)
    (by decide) (by decide) (by decide) (by unfold Completo; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ejemplo4 (D : Nat) : realizable [1,2,3,2,1] D ↔ 4 ≤ D := by
  exact criterio (d:=4) (N:=19) (t:=5) (l:=datos4) (s:=acciones4)
    (by decide) (by decide) (by decide) (by unfold Completo; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Particion592.Reflejo.Cortas
#check Particion592.Reflejo.Cortas.ejemplo2
#print axioms Particion592.Reflejo.Cortas.ejemplo2
#check Particion592.Reflejo.Cortas.ejemplo3
#print axioms Particion592.Reflejo.Cortas.ejemplo3
#check Particion592.Reflejo.Cortas.ejemplo4
#print axioms Particion592.Reflejo.Cortas.ejemplo4
