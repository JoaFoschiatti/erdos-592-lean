import Entornos

/-!
# Un turno y su estado a la salida

Una marca entrega el turno con una tarea que aún deberá terminar.
Al terminar se entrega el turno por última vez. Una palabra que ya
ha terminado solo admite que la otra termine sin más marcas.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso

inductive Pos (A : Type) : Type 1 where
  | abierta (h : Lista) (p : Proceso A)
  | cerrada (h : Lista) (a : A)

variable {A B : Type} {p : Proceso A} {q : Proceso B} {h k : Lista}
  {x : Pos A} {y : Pos B} {P R : Pos A → Prop}

def pulso (p : Proceso A) (h : Lista) (P : Pos A → Prop) : Prop :=
  match p with
  | .da v => P (.cerrada h v)
  | .elige _ r => ∃ j, pulso (r j) h P
  | .consulta F r => ∃ᶠ j in F, pulso (r j) h P
  | .marca s t => P (.abierta (h++[s]) t)

theorem pulso_mono (e : ∀ t, P t → R t) (u : pulso p h P) : pulso p h R := by
  induction p with
  | da | marca => exact e _ u
  | elige _ _ ih =>
    obtain ⟨j,t⟩ := u
    exact ⟨j,ih j t⟩
  | consulta _ _ ih => exact u.mono fun j g => ih j g

theorem pulso_nulo (p : Proceso A) (h : Lista) : ¬pulso p h (fun _ => False) := by
  induction p with
  | da | marca => exact id
  | elige _ _ ih =>
    rintro ⟨j,t⟩
    exact ih j t
  | consulta _ _ ih => exact not_frequently.mpr (Eventually.of_forall ih)

theorem pulso_union (p : Proceso A) (h : Lista) (P R : Pos A → Prop) :
    pulso p h (fun y => P y ∨ R y) ↔ pulso p h P ∨ pulso p h R := by
  induction p with
  | da | marca => rfl
  | elige _ _ ih => simp only [pulso,ih,exists_or]
  | consulta _ _ ih => simp only [pulso,ih,frequently_or_distrib]

def entorno (A : Type) : Entorno (Pos A) where
  turno P t := match t with
    | .cerrada .. => False
    | .abierta h p => pulso p h P
  vacio t := by
    cases t with
    | cerrada => exact id
    | abierta => exact pulso_nulo _ _
  suma P R t := by
    cases t with
    | cerrada => exact ⟨Or.inl,fun q => q.elim id id⟩
    | abierta => exact pulso_union _ _ _ _

abbrev Meta (A B : Type) := Lista → Lista → A → B → Prop

def cambiar (G : Meta A B) : Meta B A := fun x y a b => G y x b a

def detras (G : Meta A B) (a : A) (h : Lista) : Pos B → Prop
  | .abierta .. => False
  | .cerrada k b => G h k a b

def salida (G : Meta A B) (h : Lista) (a : A) (l : Lista) : Pos B → Prop
  | .cerrada k b => G (h++l) k a b
  | .abierta k q => pulso q k (detras G a (h++l))

def Vence (G : Meta A B) : Pos A → Pos B → Prop
  | .cerrada h a, y => detras G a h y
  | .abierta h p, y => p.eval (entorno B) (salida G h) y

def Duelo (G : Meta A B) (p : Proceso A) (q : Proceso B) :=
  Vence G (.abierta [] p) (.abierta [] q)

variable {G : Meta A B} {v : A} {w : B}

theorem salida_lista (G : Meta A B) (s : Senal) (h : Lista) :
    (fun v l => salida G h v (s::l)) = salida G (h++[s]) := by
  funext v l y
  cases y <;> simp [salida]

theorem ante_cerrado (p : Proceso A) (h k : Lista) (G : Meta A B) (w : B) :
    Vence G (.abierta h p) (.cerrada k w) ↔ pulso p h (detras (cambiar G) w k) := by
  induction p with
  | da => simp [Vence,eval,salida,pulso,detras,cambiar]
  | marca => rfl
  | elige _ _ ih =>
    simp only [Vence] at ih
    simp only [Vence,eval,pulso,ih]
  | consulta _ _ ih =>
    simp only [Vence] at ih
    simp only [Vence,eval,pulso,ih]

theorem dar_turno (G : Meta A B) (h : Lista) (v : A) (y : Pos B) :
    Vence G (.abierta h (.da v)) y ↔ Vence (cambiar G) y (.cerrada h v) := by
  cases y with
  | cerrada => simp [Vence,eval,salida,detras,cambiar]
  | abierta k q =>
    rw [ante_cerrado]
    simp [Vence,eval,salida]
    rfl

theorem marcar_turno (G : Meta A B) (h : Lista) (p : Proceso A) (s : Senal)
    (k : Lista) (q : Proceso B) :
    Vence G (.abierta h (.marca s p)) (.abierta k q) ↔
      pulso q k (Vence G (.abierta (h++[s]) p)) := by
  rw [Vence,eval,salida_lista]
  exact Iff.rfl

/-- Podemos leer cualquiera de las dos palabras como la tarea y la
otra como su entorno. La palabra menor comienza en ambas lecturas. -/
theorem intercambio (p : Proceso A) (q : Proceso B) (G : Meta A B) (h k : Lista) :
    Vence G (.abierta h p) (.abierta k q) ↔
      pulso p h (fun t => Vence (cambiar G) (.abierta k q) t) := by
  induction p generalizing q h k with
  | da v => exact dar_turno G h v _
  | elige _ _ ih | consulta _ _ ih =>
    simp only [Vence] at ih
    simp only [Vence,eval,pulso,ih]
  | marca s p ih =>
    rw [marcar_turno,pulso]
    induction q generalizing k with
    | da v => exact (dar_turno (cambiar G) k v _).symm
    | elige _ _ iq | consulta _ _ iq =>
      simp only [Vence] at iq
      simp only [Vence,eval,pulso,iq]
    | marca t q =>
      rw [pulso,marcar_turno]
      exact ih q _ _

theorem pasar (G : Meta A B) (h : Lista) (p : Proceso A) (s : Senal) (y : Pos B) :
    Vence G (.abierta h (.marca s p)) y ↔ Vence (cambiar G) y (.abierta (h++[s]) p) := by
  cases y with
  | cerrada => rfl
  | abierta => exact intercambio _ _ _ _ _

end Particion592.Interaccion
#print axioms Particion592.Interaccion.intercambio
#print axioms Particion592.Interaccion.pasar
