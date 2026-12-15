import Compilacion
import Recuento

/-!
# Tres operaciones y sus descripciones

El primer parámetro de cada operación se vincula exactamente al espacio
de listas utilizado en el cálculo ordinal y en la normalización.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Modelos (Operacion Hijos)
open Proyecciones

variable {a b c d : Ord} {G M : Type} {H : Hijos d} {p : Aux H.B (Option M)}
   {D : G → Adorno M} {Z : G → Banda} {C : Compatible G} {F : G → Rama H.B}

def registrar_nivel (H : Hijos d) (o : Operacion a) (n : ℕ) (p : Aux H.B (Option M)) :
    Aux (H.elevar o n).V (Option (Grupo M)) :=
  match o with
  | .uno => Aux.natural Modelos.semillas H.referencia p
  | .grande D h =>
    let _ := H.noVacio
    Aux.grande (Cierre.para_listas D) p a (H.inicial D h n)

theorem borrar_nivel (H : Hijos d) (o : Operacion a) (n : ℕ) (p : Aux H.B (Option M)) :
    Aux.olvida (registrar_nivel H o n p) = subir H o n (Aux.olvida p) := by
  cases o with
  | uno => exact Aux.olvida_natural _ _ _
  | grande D h => let _ := H.noVacio; exact Aux.olvida_grande (Cierre.para_listas D) p a (H.inicial D h n)

theorem contar_nivel (o : Operacion a) (n : ℕ) {f : M → ℕ}
    (h : Cuenta p (masa f)) :
    Cuenta (registrar_nivel H o n p) (masa (peso_grupo f)) := by
  cases o with
  | uno => exact h.natural _ _
  | grande D t => let _ := H.noVacio; exact h.grande (Cierre.para_listas D) a (H.inicial D t n)

theorem compilar_nivel [Finite G] (o : Operacion a) (n : ℕ)
    (h : Realiza H.referencia p D Z C F) :
    ∃ f, Compila (H.elevar o n).referencia (registrar_nivel H o n p) D Z C n f := by
  cases o with
  | uno => exact ⟨_,h.natural Modelos.libre n⟩
  | grande L t =>
    let _ := H.noVacio
    exact ⟨_,h.lista (Cierre.para_listas L) (inicia H L t n).2⟩

abbrev Forma0 := Unit
abbrev Forma1 := Grupo Forma0
abbrev Forma2 := Grupo Forma1
abbrev Forma3 := Grupo Forma2
abbrev Forma := Option Forma3

def hojas := masa (peso_grupo (peso_grupo (peso_grupo (fun _ : Unit => 1))))

abbrev Molde1 (L n : ℕ) := Pauta (Letra L) n
abbrev Molde2 (L n : ℕ) := Pauta (Molde1 L n) n
abbrev Molde (L n : ℕ) := Pauta (Molde2 L n) n

def dibuja1 (L n : ℕ) : Molde1 L n → Adorno Forma1 := lee_grupo da_letra
def dibuja2 (L n : ℕ) : Molde2 L n → Adorno Forma2 := lee_grupo (dibuja1 L n)
def dibuja (L n : ℕ) (v : Molde L n) : Adorno Forma := Paquete (lee (dibuja2 L n) v.val)

def banda1 (L n : ℕ) : Molde1 L n → Banda := zonas region_letra n
def banda2 (L n : ℕ) : Molde2 L n → Banda := zonas (banda1 L n) n
def banda (L n : ℕ) : Molde L n → Banda := zonas (banda2 L n) n

def sirven1 (L n : ℕ) := se_juntan region_letra (par_letra L) n
def sirven2 (L n : ℕ) := se_juntan (banda1 L n) (sirven1 L n) n
def sirven (L n : ℕ) := se_juntan (banda2 L n) (sirven2 L n) n

def auxiliar3 (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :
    Aux (capa3 x y z n).V Forma :=
  registrar_nivel (capa2 x y n).hijos z n
    (registrar_nivel (capa1 x n).hijos y n
      (registrar_nivel Modelos.baseNatural x n (Aux.inicio Modelos.semillas)))

theorem borrar3 (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :
    Aux.olvida (auxiliar3 x y z n)=fisica x y z n := by
  erw [auxiliar3,fisica,borrar_nivel,borrar_nivel,borrar_nivel,Aux.olvida_inicio]

theorem contar3 (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :
    Cuenta (auxiliar3 x y z n) hojas :=
  contar_nivel (H:=(capa2 x y n).hijos) z n (contar_nivel (H:=(capa1 x n).hijos) y n
    (contar_nivel (H:=Modelos.baseNatural) x n (Cuenta.inicio Modelos.semillas)))

structure Instancia {A : Type} (L n : ℕ) (μ : Ultrafilter A) (p : Aux A Forma)
    (F : Molde L n → Rama A) : Prop where
  proy : ∀ l, Proyecta p (dibuja L n l) (F l).juego
  finita : ∀ l, Pocos (dibuja L n l)
  zona : ∀ l, (F l).zona=banda L n l
  junta : ∀ {i a b l t}, sirven L n i a b l t → Afin i a b μ (F l) (F t)

theorem compilar3 (x : Operacion a) (y : Operacion b) (z : Operacion c) (L n : ℕ) :
    ∃ F, Instancia L n (capa3 x y z n).referencia (auxiliar3 x y z n) F := by
  obtain ⟨f,u⟩ := compilar_nivel (H:=Modelos.baseNatural) x n
    (realiza_letra L Modelos.semillas)
  obtain ⟨g,v⟩ := compilar_nivel (H:=(capa1 x n).hijos) y n u.toRealiza
  obtain ⟨w,k⟩ := compilar_nivel (H:=(capa2 x y n).hijos) z n v.toRealiza
  exact ⟨w,k.todo,fun l m => pocas_lecturas v.finita l.val (desplegar m),k.sitio,k.junta⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.compilar3
#print axioms Particion592.Interaccion.contar3
