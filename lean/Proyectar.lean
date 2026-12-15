import Equivalencia

/-!
# Proyectar las dos palabras de una partida por separado

El dato M guarda la forma de la selección auxiliar tras quitar marcas.
Una realización admite una lista de señales para esa forma. Basta
que haya finitas listas para cada forma individual. El conjunto de
todas las formas puede ser infinito.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso

abbrev Adorno (M : Type) := M → Lista → Prop
abbrev Aux (A M : Type) := Proceso (A × M)

def Pocos {M : Type} (R : Adorno M) := ∀ m, Finite {l // R m l}

def Proyecta {A M : Type} (p : Aux A M) (R : Adorno M) (q : Proceso A) : Prop :=
  ∀ {W : Type 1} (E : Entorno W) (K : A → Lista → W → Prop) (w : W),
    p.eval E (fun u _ t => ∃ l, R u.2 l ∧ K u.1 l t) w → q.eval E K w

variable {A B M N I : Type} {p : Aux A M} {q : Aux B N}
  {P : Proceso A} {Q : Proceso B} {R : Adorno M} {S : Adorno N}

def con_izquierda (R : Adorno M) (G : Meta A B) : Meta (A × M) B :=
  fun _ r v w => ∃ l, R v.2 l ∧ G l r v.1 w

def con_derecha (S : Adorno N) (G : Meta A B) : Meta A (B × N) :=
  fun l _ v w => ∃ r, S w.2 r ∧ G l r v w.1

def adornar (R : Adorno M) (S : Adorno N) (G : Meta A B) :=
  con_izquierda R (con_derecha S G)

theorem salida_adornada (h : Pocos R) {G : Meta A B} {v : A × M} {r : Lista} {t : Pos B}
    (a : salida (con_izquierda R G) [] v r t) :
    ∃ l, R v.2 l ∧ salida G [] v.1 l t := by
  cases t with
  | cerrada => exact a
  | abierta k z =>
    let f := fun j : {l // R v.2 l} => detras G v.1 j.val
    let _ := h v.2
    have b : (entorno B).turno (fun t => ∃ j, f j t) (.abierta k z) := by
      change pulso z k _
      refine pulso_mono ?_ a
      intro u g
      cases u with
      | abierta => contradiction
      | cerrada =>
        obtain ⟨j,r,w⟩ := g
        exact ⟨⟨j,r⟩,w⟩
    obtain ⟨j,w⟩ := ((entorno B).finito f _).mp b
    exact ⟨_,j.property,w⟩

theorem Proyecta.primera (f : Proyecta p R P) (h : Pocos R)
    {G : Meta A B} {t : Pos B} (e : Vence (con_izquierda R G) (.abierta [] p) t) :
    Vence G (.abierta [] P) t :=
  f (entorno B) (salida G []) t (eval_mono (fun _ _ _ => salida_adornada h) e)

theorem Proyecta.segunda (f : Proyecta q S Q) (h : Pocos S) {G : Meta A B}
    (e : Duelo (con_derecha S G) P q) : Duelo G P Q := by
  apply (intercambio P Q G [] []).mpr
  refine pulso_mono ?_ ((intercambio P q (con_derecha S G) [] []).mp e)
  intro t ht
  exact f.primera (G:=cambiar G) h ht

theorem Proyecta.duelo (f : Proyecta p R P) (g : Proyecta q S Q)
    (h : Pocos R) (k : Pocos S) {G : Meta A B} (e : Duelo (adornar R S G) p q) :
    Duelo G P Q := g.segunda k (f.primera h e)

/-- Si el terminal auxiliar deja elegir entre finitos papeles o datos,
se puede elegir uno de ellos antes de empezar. -/
theorem fijar_tipo [Finite I] {G : I → Meta A B} (p : Proceso A) (q : Proceso B)
    (e : Duelo (fun l r x y => ∃ j, G j l r x y) p q) : ∃ j, Duelo (G j) p q :=
  (vence_finito G _ _).mp e

theorem Proyecta.restringir {R' : Adorno M} (u : Proyecta p R P)
    (e : ∀ m l, R' m l → R m l) : Proyecta p R' P := by
  intro W E K w h
  apply u
  refine eval_mono ?_ h
  rintro v _ t ⟨l,z,k⟩
  exact ⟨l,e _ _ z,k⟩

theorem Proyecta.elegir [Finite I] {r : I → Adorno M} {f : I → Proceso A}
    (u : ∀ i, Proyecta p (r i) (f i)) :
    Proyecta p (fun m l => ∃ i, r i m l) (elige I f) := by
  intro W E K w h
  let d := fun (i : I) (v : A × M) (_ : Lista) (t : W) => ∃ l, r i v.2 l ∧ K v.1 l t
  have e : p.eval E (fun v s t => ∃ i, d i v s t) w := by
    refine eval_mono ?_ h
    rintro _ _ _ ⟨l,⟨i,z⟩,k⟩
    exact ⟨i,l,z,k⟩
  obtain ⟨i,t⟩ := (eval_finito _ _ _ _).mp e
  exact ⟨i,u i E K w t⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Proyecta.duelo
#print axioms Particion592.Interaccion.fijar_tipo
