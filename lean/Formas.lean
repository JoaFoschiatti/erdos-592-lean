import Proyectar
import Superficie

/-!
# Registrar la forma reducida sin cambiar las preguntas

Las tareas con registro devuelven el valor físico y un dato de forma.
Una hoja que no se retiene no entra en el árbol reducido. Si un nodo
pierde todos sus hijos seleccionados, también se omite.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Proceso Proyecciones

abbrev Grupo (M : Type) := {l : List M // l ≠ []}

def empaquetar {M : Type} (l : List M) : Option (Grupo M) :=
  match l with
  | [] => none
  | a::b => some ⟨a::b,List.cons_ne_nil _ _⟩

def desplegar {M : Type} : Option (Grupo M) → List M
  | none => []
  | some v => v.val

theorem vuelve {M : Type} (l : List M) : desplegar (empaquetar l)=l := by
  cases l <;> rfl

theorem empaquetar_de {M : Type} (h : Option (Grupo M)) :
    empaquetar (desplegar h)=h := by
  cases h with
  | none => rfl
  | some v =>
    obtain ⟨l,e⟩ := v
    cases l with
    | nil => contradiction
    | cons => rfl

def saltar {M : Type} : Option M → List M → List M
  | none,l => l
  | some m,l => m::l

def reducir {M : Type} (l : List (Option M)) : List M := l.filterMap id

namespace Aux

variable {A B C M N L I : Type} {μ : Ultrafilter A}

def olvida (p : Aux A M) : Proceso A := p.ligar (fun x => .da x.1)

def consigna (p : Aux A M) (f : M → N) : Aux A N :=
  p.ligar fun x => da (x.1,f x.2)

def unir (p : Aux A M) (q : A → Aux B N) (f : A → B → C) (g : M → N → L) : Aux C L :=
  p.ligar fun x => (q x.1).ligar fun y => da (f x.1 y.1,g x.2 y.2)

def blanco (μ : Ultrafilter A) (m : M) : Aux A M := consulta μ fun v => da (v,m)

theorem olvida_consigna (p : Aux A M) (f : M → N) :
    olvida (consigna p f) = olvida p := by
  rw [olvida,consigna,dos_ligar]
  rfl

theorem olvida_unir (p : Aux A M) (q : A → Aux B N) (f : A → B → C) (g : M → N → L) :
    olvida (unir p q f g) =
      (olvida p).ligar (fun a => (olvida (q a)).ligar (da ∘ f a)) := by
  simp only [olvida,unir,dos_ligar,ligar]
  rfl

theorem olvida_elige (p : I → Aux A M) :
    olvida (elige I p) = elige I (fun j => olvida (p j)) := rfl

theorem olvida_consulta (F : Filter I) (p : I → Aux A M) :
    olvida (consulta F p) = consulta F (fun j => olvida (p j)) := rfl

theorem olvida_blanco (μ : Ultrafilter A) (m : M) : olvida (blanco μ m) = mudo μ := rfl

def inicio (U : Ultrafilter ℕ) : Aux ℕ (Option Unit) :=
  consulta U fun v => elige Bool fun u =>
    if u then marca pausa (da (v,some ())) else da (v,none)

theorem olvida_inicio (U : Ultrafilter ℕ) : olvida (inicio U) = semilla U := by
  unfold inicio semilla opcion
  simp only [olvida,ligar]
  congr 1
  funext v
  congr 1
  funext u
  cases u <;> rfl

/-- El registro intermedio incluye un valor opcional por cada posición
seleccionada en la fase auxiliar. Los huecos no consumen posición. -/
def cruda (μ : Ultrafilter A) (p : Aux A (Option M)) :
    List Bool → Aux (List A) (List (Option M))
  | [] => da ([],[])
  | true::l => unir p (fun _ => cruda μ p l) List.cons List.cons
  | false::l => unir (blanco μ ()) (fun _ => cruda μ p l) List.cons (fun _ u => u)

theorem olvida_cruda (μ : Ultrafilter A) (p : Aux A (Option M)) (l : List Bool) :
    olvida (cruda μ p l) = fila μ (olvida p) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> rw [cruda,olvida_unir, fila] <;> simp only [ih] <;> rfl

def natural (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (Option M)) :
    Aux (List A) (Option (Grupo M)) :=
  elige ℕ fun n => consulta (Tuplas.serie U (n+1+1)) fun t =>
    consigna (cruda μ p (distribuir t)) (empaquetar ∘ reducir)

theorem olvida_natural (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (Option M)) :
    olvida (natural U μ p) = abrir U μ (olvida p) := by
  simp only [natural,olvida_elige,olvida_consulta,olvida_consigna,olvida_cruda,abrir]

variable {Q : Type} {T : Arbol Q A} {n : ℕ}

/-- En la lista épsilon se puede suprimir cada hijo al construirlo,
sin esperar a saber cuántos quedan después de él. -/
def cadena (C : Cierre T B) (p : Aux A (Option M)) (r : Ord) (x : Estado T μ n) :
    Aux B (List M) := by
  classical
  exact if r=0 then blanco (terminado C x) [] else
    if e : fondo x r then elige r.ToType (fun u => consulta (recurso e (saldo_menor u)).toFilter
      fun y => unir p (fun v => cadena C p (saldo u) (hijo y v)) (fun _ z => z) saltar)
    else imposible
termination_by r
decreasing_by exact saldo_menor _

def grande (C : Cierre T B) (p : Aux A (Option M)) (r : Ord) (x : Estado T μ n) :=
  consigna (cadena C p r x) empaquetar

theorem cadena_pos (C : Cierre T B) (p : Aux A (Option M)) (r : Ord) (x : Estado T μ n)
    (h : 0<r) (e : fondo x r) :
    cadena C p r x = elige r.ToType (fun u => consulta (recurso e (saldo_menor u)).toFilter
      fun y => unir p (fun v => cadena C p (saldo u) (hijo y v)) (fun _ z => z) saltar) := by
  rw [cadena,ite_eq_right h.ne',dite_eq_left e]

theorem olvida_cadena (C : Cierre T B) (p : Aux A (Option M)) (r : Ord) (x : Estado T μ n) :
    olvida (cadena C p r x) = consumir C (olvida p) r x := by
  classical
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rw [cadena,consumir]
    split
    · exact olvida_blanco _ _
    split
    · simp only [olvida_elige,olvida_consulta,olvida_unir,ih _ (saldo_menor _),
        Function.comp_def,ligar_da]
    unfold imposible
    rw [olvida_elige]
    congr 1
    funext i
    exact i.elim

theorem olvida_grande (C : Cierre T B) (p : Aux A (Option M)) (r : Ord) (x : Estado T μ n) :
    olvida (grande C p r x) = consumir C (olvida p) r x :=
  (olvida_consigna _ _).trans (olvida_cadena _ _ _ _)

end Aux
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Aux.olvida_natural
#print axioms Particion592.Interaccion.Aux.olvida_grande
