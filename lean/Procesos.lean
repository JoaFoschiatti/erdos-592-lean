import Consultas

/-!
# Procesos de una tarea en una sola vista

El resultado de una tarea puede alimentar cualquier continuación. Las
marcas entregan el turno y las consultas internas no lo entregan. El
conjunto S acota las señales de la tarea sin incluir la continuación.
-/
noncomputable section
open Filter Set
namespace Particion592.Interaccion
open Reflejo

inductive Proceso (A : Type) : Type 1 where
  | da (x : A)
  | elige (I : Type) (k : I → Proceso A)
  | consulta {I : Type} (F : Filter I) (k : I → Proceso A)
  | marca (s : Senal) (p : Proceso A)

abbrev Banda := Set Senal
def Precede (S T : Banda) := ∀ s ∈ S, ∀ t ∈ T, s.tiempo < t.tiempo

variable {A B C I V : Type} {S T R : Banda} {i a b : Actor} {s : Senal}

def Previa (S : Banda) (k : A → Dialogo V) := ∀ s ∈ S, ∀ v, antes s (k v)

def Exclusiva (i a b : Actor) (S : Banda) := ∀ s ∈ S,
  s.evento.actor=i ∧ s.evento.finaliza=false ∧ s.evento.cede a=true ∧ s.evento.cede b=false

theorem Precede.restringir (h : Precede S T) {U W} (a : U ⊆ S) (b : W ⊆ T) :
    Precede U W := fun s hs t ht => h s (a hs) t (b ht)

theorem Previa.restringir {k : A → Dialogo V} (h : Previa S k) (a : T ⊆ S) :
    Previa T k := fun s hs => h s (a hs)

namespace Proceso

def ligar (p : Proceso A) (f : A → Proceso B) : Proceso B := match p with
  | da x => f x
  | elige I k => elige I (fun i => ligar (k i) f)
  | consulta F k => consulta F (fun i => ligar (k i) f)
  | marca s p => marca s (ligar p f)

def leer (p : Proceso A) (k : A → Dialogo V) : Dialogo V := match p with
  | da x => k x
  | elige I f => .elige I fun i => leer (f i) k
  | consulta F f => pedir F fun i => leer (f i) k
  | marca s p => .marca s (leer p k)

def mudo (μ : Ultrafilter A) : Proceso A := consulta μ da

def imposible : Proceso A := elige Empty Empty.elim

/-- Restricción válida en todos los caminos, se puedan hacer favorables o no. -/
def senales (p : Proceso A) (S : Banda) : Prop := match p with
  | da _ => True
  | elige _ k => ∀ j, (k j).senales S
  | consulta _ k => ∀ j, (k j).senales S
  | marca s p => s ∈ S ∧ p.senales S

/-- Una condición sobre el valor completo, transmitida hasta el final.
Las opciones del Arquitecto son universales y las consultas se rigen
por su filtro, que puede ser impropio. -/
def cumple (p : Proceso A) (P : A → Prop) : Prop := match p with
  | da x => P x
  | elige _ k => ∀ j, (k j).cumple P
  | consulta F k => ∀ᶠ j in F, (k j).cumple P
  | marca _ p => p.cumple P

def transmite (p : Proceso A) (μ : Ultrafilter A) := ∀ P, (∀ᶠ v in μ, P v) → p.cumple P

variable {p q : Proceso A} {k : A → Dialogo V} {μ : Ultrafilter A}

theorem leer_ligar (p : Proceso A) (f : A → Proceso B) (k : B → Dialogo V) :
    (p.ligar f).leer k = p.leer (fun v => (f v).leer k) := by
  induction p with
  | da => rfl
  | elige _ _ ih | consulta _ _ ih => simp only [ligar,leer,ih]
  | marca _ _ ih => simp only [ligar,leer,ih]

theorem cumple_ligar (p : Proceso A) (f : A → Proceso B) (P : B → Prop) :
    (p.ligar f).cumple P ↔ p.cumple (fun v => (f v).cumple P) := by
  induction p with
  | da => rfl
  | elige _ _ ih => simp only [ligar,cumple,ih]
  | consulta _ _ ih => simp only [ligar,cumple,ih]
  | marca _ _ ih => exact ih

theorem senales_mono (h : p.senales S) (e : S ⊆ T) : p.senales T := by
  induction p with
  | da => exact trivial
  | elige _ _ ih | consulta _ _ ih => exact fun j => ih j (h j)
  | marca _ _ ih => exact ⟨e h.1,ih h.2⟩

theorem senales_ligar (h : p.senales S) {f : A → Proceso B} (g : ∀ v, (f v).senales S) :
    (p.ligar f).senales S := by
  induction p with
  | da x => exact g x
  | elige _ _ ih | consulta _ _ ih => exact fun j => ih j (h j)
  | marca _ _ ih => exact ⟨h.1,ih h.2⟩

theorem antes_de (h : p.senales S) (f : ∀ t ∈ S, s.tiempo < t.tiempo) (e : ∀ v, antes s (k v)) :
    antes s (p.leer k) := by
  induction p with
  | da x => exact e x
  | elige _ _ ih =>
    intro l v c
    rw [leer] at c
    cases c with
    | elige j u => exact ih j (h j) l v u
  | consulta _ _ ih => exact pedir_antes fun j => ih j (h j)
  | marca t x ih =>
    intro l v c
    rw [leer] at c
    cases c with
    | marca u =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|r
      · exact f _ h.1
      exact ih h.2 _ _ u _ r

theorem a_tiempo (h : p.senales T) (f : Precede S T) (e : Previa S k) :
    ∀ s ∈ S, antes s (p.leer k) := fun s hs => antes_de h (f s hs) (e s hs)

theorem mudo_senales (μ : Ultrafilter A) (S : Banda) : (mudo μ).senales S := fun _ => trivial

theorem mudo_transmite (μ : Ultrafilter A) : (mudo μ).transmite μ := fun _ h => h

theorem imposible_senales (S : Banda) : (imposible (A:=A)).senales S := fun i => i.elim

theorem imposible_cumple (P : A → Prop) : (imposible (A:=A)).cumple P := fun i => i.elim

theorem privada {y : Dialogo V} (h : p.senales S) (u : Exclusiva i a b S)
    (z : ∀ s ∈ S, antes s y) (g : p.cumple (fun v => Acopla i a b (k v) y)) :
    Acopla i a b (p.leer k) y := by
  induction p with
  | da x => exact g
  | elige _ _ ih => exact .pide1 fun j => ih j (h j) (g j)
  | consulta _ _ ih => exact aceptar (g.mono fun j hj => ih j (h j) hj)
  | marca s _ ih =>
    obtain ⟨l,r,t,v⟩ := u s h.1
    exact .izq l r t v (z s h.1) (ih h.2 g)

theorem solo {y : Dialogo V} (h : p.senales S) (v : p.transmite μ) (u : Exclusiva i a b S)
    (z : ∀ s ∈ S, antes s y) (g : ∀ᶠ w in μ, Acopla i a b (k w) y) :
    Acopla i a b (p.leer k) y := privada h u z (v _ g)

end Proceso

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Proceso.solo
#print axioms Particion592.Interaccion.Proceso.antes_de
