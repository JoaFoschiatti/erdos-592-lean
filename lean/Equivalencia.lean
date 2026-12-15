import Respuesta

/-!
# Relación exacta entre evaluación y favorabilidad

La evaluación de los procesos separa la señal de terminación para
permitir cambiar de papel una vez obtenida la pareja de selecciones.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso

variable {A B I : Type} {p : Proceso A} {q : Proceso B} {h k : Lista}
  {g : Meta A B} {x : Pos A} {y : Pos B}

theorem vence_elige {f : I → Proceso A} :
    Vence g (.abierta h (.elige I f)) y ↔ ∃ j, Vence g (.abierta h (f j)) y := Iff.rfl

theorem vence_consulta {F : Filter I} {f : I → Proceso A} :
    Vence g (.abierta h (.consulta F f)) y ↔ ∃ᶠ j in F, Vence g (.abierta h (f j)) y := Iff.rfl

theorem vence_mono {g' : Meta A B}
    (r : ∀ h k a b, g h k a b → g' h k a b) (e : Vence g x y) : Vence g' x y := by
  cases x with
  | cerrada h a =>
    cases y with
    | cerrada => exact r _ _ _ _ e
    | abierta => contradiction
  | abierta h p =>
    refine eval_mono ?_ e
    intro v l t u
    cases t with
    | cerrada => exact r _ _ _ _ u
    | abierta =>
      refine pulso_mono ?_ u
      intro z a
      cases z with
      | cerrada => exact r _ _ _ _ a
      | abierta => contradiction

theorem vence_finito [Finite I] (g : I → Meta A B) (x : Pos A) (y : Pos B) :
    Vence (fun h k a b => ∃ j, g j h k a b) x y ↔ ∃ j, Vence (g j) x y := by
  cases x with
  | cerrada h a =>
    cases y with
    | cerrada => rfl
    | abierta => simp [Vence,detras]
  | abierta h p =>
    simp only [Vence]
    rw [← eval_finito]
    apply eval_congr
    intro a l t
    cases t with
    | cerrada => rfl
    | abierta k q =>
      simp only [salida]
      have u : detras (fun h k a b => ∃ j, g j h k a b) a (h++l) =
          (fun t => ∃ j, detras (g j) a (h++l) t) := by
        funext t
        cases t with
        | cerrada => rfl
        | abierta => simp [detras]
      rw [u]
      exact (entorno B).finito (fun j => detras (g j) a (h++l)) (.abierta k q)

def con_fin (G : Criterio A) (s t : Senal) : Meta A A :=
  fun l r => G (l++[s]) (r++[t])

def vista (s : Senal) : Pos A → Vista A
  | .abierta h p => .abierta h (p.leer (.termina s))
  | .cerrada h a => .cerrada (h++[s]) a

private theorem cerrada (G : Criterio A) (s t : Senal) (h k : Lista) (a : A) (p : Proceso A) :
    Vence (con_fin G s t) (.abierta h p) (.cerrada k a) ↔
      Favorable G (vista s (.abierta h p)) (vista t (.cerrada k a)) := by
  induction p with
  | da v =>
    rw [dar_turno]
    exact ⟨fun g => .termina (.fin g),fun g => g.salida.ganada⟩
  | marca u p =>
    rw [pasar]
    constructor
    · intro e;contradiction
    intro e
    exact Bool.false_ne_true (e.gira.activa rfl)
  | elige _ _ ih =>
    rw [vence_elige]
    exact ⟨fun ⟨j,e⟩ => .elige j ((ih j).mp e),
      fun g => let ⟨j,u⟩ := g.solicita; ⟨j,(ih j).mpr u⟩⟩
  | consulta _ _ ih =>
    simp only [vence_consulta,vista,leer,juego_pedir] at ih ⊢
    simp only [ih]

private theorem abiertas (G : Criterio A) (s t : Senal) (p q : Proceso A) (h k : Lista) :
    Vence (con_fin G s t) (.abierta h p) (.abierta k q) ↔
      Favorable G (vista s (.abierta h p)) (vista t (.abierta k q)) := by
  induction p generalizing h k q with
  | da v =>
    rw [dar_turno]
    have u := cerrada (invertir G) t s k h v q
    exact ⟨fun g => .termina (u.mp g),fun g => u.mpr g.salida⟩
  | elige _ _ ih =>
    rw [vence_elige]
    exact ⟨fun ⟨j,e⟩ => .elige j ((ih j q h k).mp e),
      fun g => let ⟨j,u⟩ := g.solicita; ⟨j,(ih j q h k).mpr u⟩⟩
  | consulta _ _ ih =>
    simp only [vence_consulta,vista,leer,juego_pedir] at ih ⊢
    simp only [ih]
  | marca u p ih =>
    rw [pasar]
    suffices Vence (con_fin (invertir G) t s) (.abierta k q) (.abierta (h++[u]) p) ↔
        Favorable (invertir G) (vista t (.abierta k q)) (vista s (.abierta (h++[u]) p)) from
      ⟨fun g => .marca (this.mp g),fun g => this.mpr g.gira⟩
    induction q generalizing k with
    | da v =>
      rw [dar_turno]
      have z := cerrada G s t (h++[u]) k v p
      exact ⟨fun g => .termina (z.mp g),fun g => z.mpr g.salida⟩
    | elige _ _ iq =>
      rw [vence_elige]
      exact ⟨fun ⟨j,e⟩ => .elige j ((iq j k).mp e),
        fun g => let ⟨j,u⟩ := g.solicita; ⟨j,(iq j k).mpr u⟩⟩
    | consulta _ _ iq =>
      simp only [vence_consulta,vista,leer,juego_pedir] at iq ⊢
      simp only [iq]
    | marca r q =>
      rw [pasar]
      exact ⟨fun g => .marca ((ih q _ _).mp g),fun g => (ih q _ _).mpr g.gira⟩

theorem evaluacion (G : Criterio A) (s t : Senal) (x y : Pos A) :
    Vence (con_fin G s t) x y ↔ Favorable G (vista s x) (vista t y) := by
  cases x with
  | cerrada h v =>
    cases y with
    | abierta k q =>
      exact ⟨fun g => False.elim g,fun g => (Bool.false_ne_true (g.activa rfl)).elim⟩
    | cerrada => exact ⟨fun e => .fin e,fun e => e.ganada⟩
  | abierta h p =>
    cases y with
    | abierta => exact abiertas _ _ _ _ _ _ _
    | cerrada => exact cerrada _ _ _ _ _ _ _

end Particion592.Interaccion
#print axioms Particion592.Interaccion.vence_finito
#print axioms Particion592.Interaccion.evaluacion
