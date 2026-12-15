import Sumando

/-!
# Dos operaciones y los bloques de una forma

La forma de salida es una lista de bloques no vacíos de hojas iguales.
Se distingue una hoja en un bloque. Las cuatro bandas privadas son las
que preceden y siguen al bloque y las que preceden y siguen a la hoja
dentro de ese mismo bloque.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion.Espina
open Proceso Reflejo

abbrev Bloque := Grupo Unit
abbrev Forma := List Bloque
def peso (_ : Unit) : ℕ := 1
def tam (v : Bloque) := v.val.length
def total (l : Forma) := peso_lista tam l

@[simp] theorem peso_hojas (l : List Unit) : peso_lista peso l=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [peso_cons,ih,List.length_cons,peso,Nat.add_comm]

abbrev ordenar : Base where
  V := ℕ
  r := (· < ·)
  total := Modelos.baseNatural.total
  U := Modelos.semillas
  f := id
  libre := ⟨fun n => (eventually_gt_atTop n).filter_mono Modelos.libre,fun _ _ h => h⟩

def bruto : ordenar.P Unit := Aux.consigna (Aux.inicio Modelos.semillas) Option.toList

theorem normal_bruto : Normal ordenar peso bruto := by
  constructor
  · apply Cuenta.consigna (Cuenta.inicio _)
    intro m
    cases m <;> rfl
  rw [bruto,Aux.olvida_consigna,Aux.olvida_inicio]
  exact transmite_semilla _

theorem alto_bruto : ordenar.alto (ω^(0:Ord)) bruto := by
  unfold Base.alto
  erw [bruto,Aux.olvida_consigna,Aux.olvida_inicio,opow_zero]
  exact semilla_aporta Modelos.libre

def contenedor (m : List Unit) : Forma := (empaquetar m).toList

theorem contar_contenedor (m : List Unit) : total (contenedor m)=peso_lista peso m := by
  rw [peso_hojas]
  cases m with
  | nil => rfl
  | cons z m =>
    change peso_lista tam [⟨z::m,List.cons_ne_nil _ _⟩] = _
    rw [peso_cons]
    exact Nat.add_zero _

variable {A B : Base} {a b : Ord} {L : Completo ordenar A peso a}
  {R : Completo A B tam b} {s : Senal} {u : Ventana}

def rama (L : Completo ordenar A peso a) : A.P Bloque :=
  Aux.consigna (L.op.produce bruto) contenedor

def raiz (L : Completo ordenar A peso a) (R : Completo A B tam b) : B.P Bloque :=
  R.op.produce (rama L)

theorem normal_rama (L : Completo ordenar A peso a) : Normal A tam (rama L) := by
  have g := L.op.normal normal_bruto
  refine ⟨g.cuenta.consigna contar_contenedor,?_⟩
  rw [rama,Aux.olvida_consigna]
  exact g.transmite

theorem alto_rama (L : Completo ordenar A peso a) : A.alto (ω^a) (rama L) := by
  have e := L.op.eleva (opow_pos _ omega0_pos) alto_bruto
  unfold Base.alto at *
  rw [rama,Aux.olvida_consigna]
  rwa [← opow_add,zero_add] at e

theorem normal_raiz (L : Completo ordenar A peso a) (R : Completo A B tam b) :
    Normal B tam (raiz L R) := R.op.normal (normal_rama L)

theorem alto_raiz (L : Completo ordenar A peso a) (R : Completo A B tam b) :
    B.alto (ω^(a+b)) (raiz L R) := by
  rw [opow_add]
  exact R.op.eleva (opow_pos _ omega0_pos) (alto_rama L)

def golpe (s : Senal) : Adorno Unit := fun _ l => l=[s]
def filaCentral (u : Ventana) (s : Senal) := u.centro peso (golpe s)
def enBloque (u : Ventana) (s : Senal) : Adorno Bloque := fun m => filaCentral u s m.val

def punto (s : Senal) : ordenar.R := ⟨hoja Modelos.semillas s,{s}⟩

theorem ajusta (s : Senal) : Acotado peso (golpe s) {s} := by
  rintro _ _ rfl
  exact ⟨rfl,by simp⟩

theorem solo_golpe {m : Unit} {l : Lista} (h : filaCentral u s [m] l) : l=[s] := by
  obtain ⟨x,z,t,v,w,r,f,rfl,p,q,g⟩ := h
  cases x with
  | nil =>
    obtain ⟨_,e⟩ := List.cons.inj f
    subst t
    have a : v=[] := List.length_eq_zero_iff.mp p.1
    have b : r=[] := List.length_eq_zero_iff.mp g.1
    have c : w=[s] := q
    simp [a,b,c]
  | cons x l =>
    have e := congrArg List.length f
    simp at e

theorem en_inicio (u : Ventana) (s : Senal) :
    Proyecta bruto (filaCentral u s) (punto s).juego := by
  intro W E K w h
  apply Proyecta.inicio Modelos.semillas s
  refine Interpreta.mono (Interpreta.consigna h) ?_
  intro x l v
  cases x with
  | none => exact (interior v rfl).elim
  | some a => exact ⟨a,rfl,solo_golpe v⟩

theorem pocas_hojas (u : Ventana) (s : Senal) : Pocos (filaCentral u s) :=
  ((ajusta s).centro _ _).pocos (u.finita (finite_singleton _))

theorem en_bloque_acotado (u : Ventana) (s : Senal) :
    Acotado tam (enBloque u s) (u.con {s}) := by
  intro m l h
  have q := (ajusta s).centro u.pre u.pos m.val l h
  rwa [peso_hojas] at q

def central (L : Completo ordenar A peso a) (u : Ventana) (s : Senal) :=
  L.op.lee bruto u (punto s)

theorem en_rama (L : Completo ordenar A peso a) (u v : Ventana) (s : Senal) :
    Proyecta (rama L) (v.centro tam (enBloque u s)) (central L u s).juego := by
  intro W E K w h
  apply L.op.proy normal_bruto (pocas_hojas u s) (en_inicio u s)
  refine Interpreta.mono (Interpreta.consigna h) ?_
  intro m l z
  cases m with
  | nil => exact (interior z rfl).elim
  | cons x m =>
    obtain ⟨q,d,t,r,w,b,eq,rfl,g,j,k⟩ := z
    change [⟨x::m,List.cons_ne_nil _ _⟩] = q++d::t at eq
    cases q with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have a : r=[] := List.length_eq_zero_iff.mp g.1
      have c : b=[] := List.length_eq_zero_iff.mp k.1
      rw [a,c,List.nil_append,List.append_nil]
      exact j
    | cons =>
      have e := congrArg List.length eq
      simp at e

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.en_rama
#print axioms Particion592.Interaccion.Espina.alto_raiz
