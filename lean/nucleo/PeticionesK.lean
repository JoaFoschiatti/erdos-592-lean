import ProductosK
import LocalesK

/-!
# Traducción de una cláusula de perfil

Un cero elige el dominio completo de la columna. El sucesor de un
literal elige el idioma de la negación de ese literal. Si falla toda la
cláusula, cada columna satisface el idioma elegido.
-/
namespace Particion592.Nucleo
open Verificador (Partes junta girar Cubre junta_gira)

def concatenar (R : Cabecera) (U : Textos) :=
  junta ((List.range R.cantidad).map U)

def Contra (R : Cabecera) (U : Textos) := ¬Cubre 15 (concatenar R U)
def Excepcion (A : Mundo) (R : Cabecera) := Marco A R (Contra R)

def declaraciones : List Nat → List Nat
  | [] => []
  | 0::l => declaraciones l
  | (x+1)::l => x::declaraciones l

def pide (R : Cabecera) : Nat → List Nat → List Nat
  | _,[] => []
  | j,0::l => campo R.bases j::pide R (j+1) l
  | j,(x+1)::l => negado (R.codigo x)::pide R (j+1) l

def propios (R : Cabecera) : Nat → List Nat → Bool
  | _,[] => true
  | j,0::l => propios R (j+1) l
  | j,(x+1)::l => R.col (x >>> 1)==j && propios R (j+1) l

def consulta (o : Origenes) (i r : Nat) : List Nat → Bool
  | [] => false
  | q::l => i<o.cant && campo o.datos.a i==q && campo o.datos.b i==r &&
    apunta o.control (campo o.datos.c i) l

variable {A : Mundo} {R : Cabecera} {U : Textos} {j i r : Nat} {l s : List Nat}
    {t v : Partes} {o : Origenes}

theorem consultar (p : Sirven A o) (e : consulta o i r l) : Producto A l r := by
  cases l with
  | nil => contradiction
  | cons q l =>
    rw [consulta] at e
    obtain ⟨h,a⟩ := Bool.and_eq_true_iff.mp e
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨hi,rfl⟩,rfl⟩ := h
    exact p _ hi _ a

theorem elecciones (a : Admite A R U) (t : j+l.length≤R.cantidad)
    (e : propios R j l) (no : ∀ x∈declaraciones l, afirma (valores A R U) x=false) :
    Autorizadas A (pide R j l) ((List.range' j l.length).map U) := by
  induction l generalizing j with
  | nil => trivial
  | cons x l ih =>
    rw [List.length_cons] at t
    obtain ⟨good,b⟩ := a j (by omega)
    rw [List.length_cons,List.range'_succ,List.map_cons]
    cases x with
    | zero => exact ⟨good,b,ih (by omega) e no⟩
    | succ x =>
      rw [propios] at e
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
      rw [declaraciones] at no
      have n := no x List.mem_cons_self
      rw [marca (eq_of_beq p)] at n
      refine ⟨good,?_,ih (by omega) q (fun _ g => no _ (List.mem_cons_of_mem _ g))⟩
      rw [complementario,n];rfl

structure Espejos where
  cant : Nat
  der : Nat
  izq : Nat

def Espejos.fiel (E : Espejos) (A : Mundo) :=
  ∀ i<E.cant, ∀ w, ternaria w → A.acepta (campo E.der i) w →
    A.acepta (campo E.izq i) w.reverse

def verificaGiro (E : Espejos) : List Nat → List Nat → Bool
  | [],[] => true
  | q::l,i::s => i<E.cant && campo E.der i==q && verificaGiro E l s
  | [],_::_ | _::_,[] => false

def reflejadas (E : Espejos) (s : List Nat) := s.reverse.map (campo E.izq)

theorem Autorizadas.pegar (a : Autorizadas A l t) (b : Autorizadas A s v) :
    Autorizadas A (l++s) (t++v) := by
  induction l generalizing t with
  | nil => cases t <;> first | exact b | contradiction
  | cons q l ih =>
    cases t with
    | nil => contradiction
    | cons w t => exact ⟨a.1,a.2.1,ih a.2.2⟩

theorem Autorizadas.giro {E : Espejos} (g : E.fiel A) (e : verificaGiro E l s)
    (a : Autorizadas A l t) : Autorizadas A (reflejadas E s) (Verificador.girar t) := by
  induction l generalizing s t with
  | nil => cases s <;> cases t <;> first | trivial | contradiction
  | cons q l ih =>
    cases t with
    | nil => contradiction
    | cons w t =>
      cases s with
      | nil => contradiction
      | cons i s =>
        simp only [verificaGiro,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
        obtain ⟨⟨hi,rfl⟩,h⟩ := e
        have b := ih h a.2.2
        have y : Autorizadas A [campo E.izq i] [w.reverse] :=
          ⟨fun _ p => a.1 _ (List.mem_reverse.mp p),g i hi w a.1 a.2.1,trivial⟩
        simpa only [reflejadas,Verificador.girar,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
          using b.pegar y

end Particion592.Nucleo
#print axioms Particion592.Nucleo.elecciones
#print axioms Particion592.Nucleo.Autorizadas.giro
