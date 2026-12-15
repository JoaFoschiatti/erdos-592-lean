import Procesos
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Evaluar una tarea en presencia de otra partida

Una llamada al entorno ejecuta un turno de la otra palabra. Solo se
usa que la posibilidad de lograr una condición terminal conmuta con
la disyunción finita, incluida la vacía. No se presupone un número
máximo de turnos ni un conjunto finito de respuestas.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion

universe u w
structure Entorno (W : Type u) where
  turno : (W → Prop) → W → Prop
  vacio : ∀ w, ¬turno (fun _ => False) w
  suma : ∀ (p q : W → Prop) w, turno (fun t => p t ∨ q t) w ↔ turno p w ∨ turno q w

variable {W : Type u} {E : Entorno W} {I : Type w} {w : W}

theorem Entorno.mono {p q : W → Prop} (h : ∀ t, p t → q t) (u : E.turno p w) :
    E.turno q w := by
  have a := (E.suma p q w).mpr (.inl u)
  have e : (fun x => p x ∨ q x) = q := funext fun t =>
    propext ⟨fun t => t.elim (h _) id,.inr⟩
  rwa [e] at a

private theorem con_lista (E : Entorno W) (f : I → W → Prop) (w : W) (l : List I) :
    E.turno (fun t => ∃ j ∈ l, f j t) w ↔ ∃ j ∈ l, E.turno (f j) w := by
  induction l with
  | nil => simp [E.vacio]
  | cons a l ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,E.suma,ih]

theorem Entorno.finito [Finite I] (E : Entorno W) (f : I → W → Prop) (w : W) :
    E.turno (fun t => ∃ j, f j t) w ↔ ∃ j, E.turno (f j) w := by
  classical
  let _ := Fintype.ofFinite I
  simpa using con_lista E f w (Finset.univ : Finset I).toList

namespace Proceso
variable {A B : Type} {p : Proceso A} {K L : A → Lista → W → Prop}

def eval (p : Proceso A) (E : Entorno W) (K : A → Lista → W → Prop) (w : W) : Prop :=
  match p with
  | .da v => K v [] w
  | .elige _ k => ∃ j, (k j).eval E K w
  | .consulta F k => ∃ᶠ j in F, (k j).eval E K w
  | .marca s q => E.turno (q.eval E (fun v l => K v (s::l))) w

theorem eval_mono (h : ∀ v l t, K v l t → L v l t)
    (a : p.eval E K w) : p.eval E L w := by
  induction p generalizing K L w with
  | da x => exact h x [] w a
  | elige _ _ ih =>
    obtain ⟨j,e⟩ := a
    exact ⟨j,ih j h e⟩
  | consulta _ _ ih => exact a.mono fun j e => ih j h e
  | marca s _ ih =>
    exact Entorno.mono (p:=fun t => _) (q:=fun t => _)
      (fun _ e => ih (K:=fun v l => K v (s::l))
        (L:=fun v l => L v (s::l)) (fun _ _ _ => h _ _ _) e) a

theorem eval_congr (h : ∀ v l t, K v l t ↔ L v l t) :
    p.eval E K w ↔ p.eval E L w :=
  ⟨eval_mono (fun v l t => (h v l t).mp),eval_mono (fun v l t => (h v l t).mpr)⟩

theorem eval_ligar (p : Proceso A) (f : A → Proceso B) (E : Entorno W)
    (K : B → Lista → W → Prop) (w : W) :
    (p.ligar f).eval E K w ↔
      p.eval E (fun u l => (f u).eval E (fun v r => K v (l++r))) w := by
  induction p generalizing K w with
  | da => rfl
  | elige _ _ ih | consulta _ _ ih => simp only [ligar,eval,ih]
  | marca s p ih =>
    simp only [ligar,eval]
    have he := funext fun t => propext (ih (fun v l => K v (s::l)) t)
    rw [he]
    rfl

theorem eval_finito [Finite I] (p : Proceso A) (E : Entorno W)
    (f : I → A → Lista → W → Prop) (w : W) :
    p.eval E (fun v l t => ∃ j, f j v l t) w ↔ ∃ j, p.eval E (f j) w := by
  induction p generalizing f w with
  | da => rfl
  | elige _ _ ih =>
    simp only [eval,ih]
    exact exists_comm
  | consulta _ _ ih =>
    simp only [eval,ih]
    exact frequently_exists
  | marca s p ih =>
    simp only [eval]
    have e := funext fun t => propext (ih (fun j v l => f j v (s::l)) t)
    rw [e,Entorno.finito]

theorem eval_falso (p : Proceso A) (E : Entorno W) (w : W) :
    ¬p.eval E (fun _ _ _ => False) w := by
  have h := eval_finito p E (fun _ : Empty => fun _ _ _ => False) w
  simpa using h

theorem eval_alguno (h : p.eval E K w) : ∃ v l t, K v l t := by
  by_contra e
  exact eval_falso p E w (eval_mono (fun v l t r => e ⟨v,l,t,r⟩) h)

theorem eval_union (p : Proceso A) (E : Entorno W) (K L : A → Lista → W → Prop) (w : W) :
    p.eval E (fun v l t => K v l t ∨ L v l t) w ↔ p.eval E K w ∨ p.eval E L w := by
  simpa only [Bool.exists_bool, Bool.false_eq_true,↓reduceIte] using
    eval_finito p E (fun j : Bool => if j then L else K) w

theorem eval_test {P : A → Prop} (u : p.cumple P) (h : p.eval E K w) :
    p.eval E (fun v l t => P v ∧ K v l t) w := by
  induction p generalizing K w with
  | da x => exact ⟨u,h⟩
  | elige _ _ ih =>
    obtain ⟨j,e⟩ := h
    exact ⟨j,ih j (u j) e⟩
  | consulta _ _ ih =>
    exact (h.and_eventually u).mono fun j e => ih j e.2 e.1
  | marca s p ih =>
    rw [eval] at h ⊢
    exact Entorno.mono (fun _ e => ih (K:=fun v l => K v (s::l)) u e) h

theorem eval_mudo {μ : Ultrafilter A} :
    (mudo μ).eval E K w ↔ ∀ᶠ v in μ, K v [] w :=
  Ultrafilter.frequently_iff_eventually

end Proceso
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Proceso.eval_ligar
#print axioms Particion592.Interaccion.Proceso.eval_finito
#print axioms Particion592.Interaccion.Proceso.eval_test
