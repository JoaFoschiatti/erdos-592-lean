import AporteLista
import Apertura
import ReduccionPositiva

/-!
# El proceso físico de tres operaciones

La rama roja se deduce de la falta de un plan azul en una sola partida
auxiliar sobre el espacio normalizado. Esta partida aún no conoce
ninguna etiqueta ni los papeles de los tres vértices.
-/
noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion
open Proyecciones Rangos
open Modelos (Hijos Espacio Operacion Escalera)

variable {a b c d : Ord} {H : Hijos d} {p : Proceso H.B} {n : ℕ}

theorem mas_finito (h : ω^a=a) (n : ℕ) : (n:Ord)+1+a=a := by
  have pos : 0<a := by rw [← h];exact opow_pos _ omega0_pos
  have z : (n:Ord)+1 < ω^(1:Ord) := by rw [← Nat.cast_succ,opow_one];exact natCast_lt_omega0 _
  exact add_of_omega0_opow_le z (h ▸
    (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr pos.ne'))

theorem inicia (H : Hijos d) (D : Escalera a) (h : ω^a=a) (n : ℕ) :
    Cono [] (H.inicial D h n) ∧ fondo (H.inicial D h n) a := by
  obtain ⟨t,g⟩ := H.inicial_spec D h n
  exact ⟨t,by unfold fondo;rw [mas_finito h];exact g⟩

def subir (H : Hijos d) (o : Operacion a) (n : ℕ) (p : Proceso H.B) :
    Proceso (H.elevar o n).V :=
  match o with
  | .uno => abrir Modelos.semillas H.referencia p
  | .grande D h =>
    let _ := H.noVacio
    consumir (Cierre.para_listas D) p a (H.inicial D h n)

structure Firme (H : Hijos d) (p : Proceso H.B) : Prop where
  usa : Usa H.referencia H.r (ω^d) p
  libre : ∃ f, Libre H.referencia H.r f

def SirveEn (E : Espacio d) (p : Proceso E.V) :=
  Aporta E.referencia E.r E.escala.nombre (ω^d) p ∧
  Libre E.referencia E.r E.escala.nombre

theorem inicio_firme : Firme Modelos.baseNatural (semilla Modelos.semillas) := by
  refine ⟨?_,id,fun n => (eventually_gt_atTop n).filter_mono Modelos.libre,fun _ _ v => v⟩
  rw [opow_zero]
  exact (semilla_aporta Modelos.libre).usa

theorem Firme.agregar (u : Firme H p) (o : Operacion a) (n : ℕ) :
    SirveEn (H.elevar o n) (subir H o n p) := by
  obtain ⟨x,⟨f,t⟩⟩ := u
  have pos : 0 < ω^d := opow_pos _ omega0_pos
  unfold SirveEn
  rw [opow_add]
  cases o with
  | uno =>
    rw [opow_one]
    exact ⟨abrir_aporta Modelos.libre t pos x,abrir_libre Modelos.libre _ _⟩
  | grande D h =>
    let _ := H.noVacio
    obtain ⟨l,g⟩ := inicia H D h n
    rw [h]
    exact ⟨lista_aporta l g pos x,libre_lista _ l⟩

theorem SirveEn.hijos {E : Espacio d} {p : Proceso E.V} (u : SirveEn E p) :
    Firme E.hijos p := ⟨u.1.usa,_,u.2⟩

def capa1 (x : Operacion a) (n : ℕ) := Modelos.baseNatural.elevar x n
def capa2 (x : Operacion a) (y : Operacion b) (n : ℕ) := (capa1 x n).hijos.elevar y n
def capa3 (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :=
  (capa2 x y n).hijos.elevar z n

def fisica (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :
    Proceso (capa3 x y z n).V :=
  subir (capa2 x y n).hijos z n (subir (capa1 x n).hijos y n
    (subir Modelos.baseNatural x n (semilla Modelos.semillas)))

theorem tres_capas (x : Operacion a) (y : Operacion b) (z : Operacion c) (n : ℕ) :
    SirveEn (capa3 x y z n) (fisica x y z n) :=
  (((inicio_firme.agregar x n).hijos.agregar y n).hijos.agregar z n)

def SinPlan (E : Espacio d) (p : Proceso E.V) :=
  ∀ G : E.V → E.V → Prop, (∀ {x y}, G x y → G y x) →
    (∀ x y z, G x y → G x z → G y z → False) → ¬Duelo (color G) p p

theorem por_proceso {E : Espacio d} {p : Proceso E.V} (h : SirveEn E p)
    (q : SinPlan E p) (num : d.card ≤ ℵ₀) : Modelos.Particion (ω^(ω^d)) := by
  intro R B compl
  classical
  by_cases e : ∃ S, B.IsClique S ∧ #S=3
  · exact .inr e
  left
  have t : ∀ x y z, B.Adj x y → B.Adj x z → B.Adj y z → False :=
    fun _ _ _ i j k => e (Modelos.terna B i j k)
  obtain ⟨f,_,ord⟩ := E.colorear num (fun h => h.symm) t _ (Modelos.entera _)
  let G := fun x y => B.Adj (f x) (f y)
  have s : ∀ {x y}, G x y → G y x := fun u => u.symm
  have l := q G s (fun _ _ _ => t _ _ _)
  obtain ⟨S,z,u⟩ := Nodo.falta_azul s (fun x y a => (ord x y a).2) h.1.numerado
    (opow_pos _ omega0_pos) (Modelos.enumeracion (Modelos.potencia_numerable num)) l
  refine ⟨f '' S,?_,Modelos.tipo_alto _ (z.imagen f (fun x _ y _ m => (ord x y m).1))⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  have red : ¬B.Adj (f x) (f y) := by
    rcases E.total x y with eq|lt|lt
    · exact (ne (congrArg f eq)).elim
    · exact u x hx y hy lt
    exact fun k => u y hy x hx lt k.symm
  rw [← compl.symm.compl_eq]
  exact (SimpleGraph.compl_adj B _ _).mpr ⟨ne,red⟩

theorem basta_sin_plan (x : Operacion a) (y : Operacion b) (z : Operacion c)
    (num : (a+b+c).card ≤ ℵ₀) (h : SinPlan (capa3 x y z n) (fisica x y z n)) :
    Modelos.Particion (ω^(ω^(a+b+c))) := by
  have t : (0+a+b+c).card ≤ ℵ₀ := by rwa [zero_add]
  simpa only [zero_add] using por_proceso (tres_capas x y z n) h t

end Particion592.Interaccion
#print axioms Particion592.Interaccion.tres_capas
#print axioms Particion592.Interaccion.basta_sin_plan
