import Textos
import Unitarias

/-!
# Verificador ejecutable y teorema de corrección

«comprobar» es una función pura sobre tres textos. La conclusión de
«comprobar_bien» no depende del formato ni de supuestos de integridad
de los datos. Se comprueban los dominios propuestos y que la unión de
los lenguajes demostrados cubra todas las palabras impares.
-/
namespace Particion592.Verificador
open Certificados

def literal (x : String) : Literal :=
  let i := x.toInt?.getD 0
  ⟨i.natAbs,i>0⟩

def traducirLinea (s : String) : FilaPrueba :=
  match palabras s with
  | [] => ⟨[],.deduccion []⟩
  | "+"::l => ⟨l.map literal,.dominio⟩
  | "r"::l =>
    let linea := l.takeWhile (· != "0")
    let justificacion := ((l.drop linea.length).drop 1).takeWhile (· != "0")
    ⟨linea.map literal,.deduccion (justificacion.map numero)⟩
  | t::l =>
    let (b,q) := orientada t
    ⟨l.map literal,.perfil b q⟩

def variableDe (s : String) : Condicion :=
  match palabras s with
  | _::j::_::_::l => ⟨numero j,tabla (l.map numero) #[]⟩
  | _ => ⟨0,#[]⟩

structure Caso where
  columnas : Columnas
  variables : Variables
  pasos : List String

def caso (d : Columnas) (s : String) : Caso :=
  let l := ((lineas s).drop 1).takeWhile (· != "fin")
  let variables := l.takeWhile fun x => x.startsWith "@ "
  ⟨d,(variables.map variableDe).toArray,l.drop variables.length⟩

def casos (cab factores : String) :=
  (bases cab "c ").zipWith caso ((factores.splitOn "caso ").drop 1)

def revisarCaso (D : Nat) (c : Caso) : Option AF :=
  if revisar D c.variables c.columnas traducirLinea c.pasos #[] then dominio c.columnas else none

def verificarCasos (D : Nat) : List Caso → Option (List AF)
  | [] => some []
  | c::l => (revisarCaso D c).bind fun a => (verificarCasos D l).map (List.cons a)

def comprobar (D : Nat) (cab perfiles factores : String) : Bool :=
  let x := listasDirectas cab perfiles
  verListas D x && match verificarCasos D (casos cab factores) with
    | none => false
    | some t => agotar (dominios x ++ t)

variable {D : Nat} {a : AF} {c : Caso} {l : List Caso} {s : List AF}

theorem revisarCaso_bien (e : revisarCaso D c=some a) : CubreAF D a := by
  unfold revisarCaso at e
  split at e
  · next h =>
    intro w v u
    obtain ⟨s,b,rfl⟩ := dominio_bien e v u
    exact revisar_bien h b (by intro _ g;contradiction)
  cases e

theorem verificarCasos_bien (e : verificarCasos D l=some s) : ∀ d∈s, CubreAF D d := by
  induction l generalizing s with
  | nil =>
    rw [verificarCasos] at e
    cases e
    simp
  | cons c l ih =>
    rw [verificarCasos] at e
    obtain ⟨d,v,z⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨t,g,rfl⟩ := Option.map_eq_some_iff.mp z
    exact List.forall_mem_cons.mpr ⟨revisarCaso_bien v,ih g⟩

theorem comprobar_bien {cab perfiles factores : String}
    (e : comprobar D cab perfiles factores=true) : Exhaustivo D := by
  obtain ⟨h,u⟩ := Bool.and_eq_true_iff.mp e
  cases t : verificarCasos D (casos cab factores) with
  | none =>
    rw [t] at u
    exact (Bool.false_ne_true u).elim
  | some s =>
    rw [t] at u
    refine agotar_bien (t:=dominios (listasDirectas cab perfiles) ++ s) u ?_
    intro a ha
    rcases List.mem_append.mp ha with l|r
    · exact verListas_bien h _ l
    exact verificarCasos_bien t _ r

end Particion592.Verificador
#check Particion592.Verificador.comprobar_bien
#print axioms Particion592.Verificador.comprobar_bien
