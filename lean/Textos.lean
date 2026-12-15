import Restar

/-!
# Entradas del verificador de lenguajes

Este módulo convierte el texto en candidatos para las verificaciones.
La corrección matemática vale para cualesquiera candidatos. En particular
no hace falta dar por correcta la lista de dominios auxiliares.
-/
namespace Particion592.Verificador

def numero (t : String) : Nat := t.toNat?.getD 0

def palabras (t : String) : List String := (t.splitOn " ").filter fun u => !u.isEmpty

def lineas (t : String) : List String := (t.splitOn "\n").filter fun u => !u.isEmpty

def tabla : List Nat → AF → AF
  | f::a::b::c::l,s => tabla l (s.push ⟨a,b,c,f==1⟩)
  | _,s => s

def extraer : Nat → List Nat → Columnas
  | _ ,[] => []
  | 0,_ => []
  | r+1,n::l => tabla (l.take (4*n)) #[] :: extraer r (l.drop (4*n))

def datosLinea (t : String) :=
  let l := ((palabras t).drop 1).map numero
  extraer l.length l

def bases (cab : String) (c : String) :=
  ((lineas cab).filter fun u => u.startsWith c).map datosLinea

structure ListaDirecta where
  base : AF
  pruebas : List Receta

def especiales : List Columnas → List String → List ListaDirecta
  | (d::_)::ds,z::zs =>
    let n := numero ((palabras z).getLast?.getD "")
    (⟨d,(zs.take n).map receta⟩) :: especiales ds (zs.drop n)
  | _,_ => []

def listasDirectas (cab perfiles : String) := especiales (bases cab "d ") (lineas perfiles)

def verListas (D : Nat) (l : List ListaDirecta) :=
  l.all fun p => quitar D p.pruebas p.base

def dominios (l : List ListaDirecta) := l.map ListaDirecta.base

theorem verListas_bien {D : Nat} {l : List ListaDirecta} (h : verListas D l) :
    ∀ a ∈ dominios l, CubreAF D a := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact quitar_correcto (List.all_eq_true.mp h _ hp)

end Particion592.Verificador
#print axioms Particion592.Verificador.verListas_bien
