import EmitirK

/-!
# Trasladar cláusulas entre bancos de distinta organización

La tabla cuyo contenido se usa como hipótesis en las deducciones puede
ordenar las cláusulas de modo distinto a la tabla de los autómatas. Se
comprueba cada referencia con el mismo principio de lectura de una hoja.
-/
namespace Particion592.Nucleo

def Incluye (s t : Banco) := ∀ H, Acredita H s → Acredita H t

theorem individual (s : Banco) (i : Nat) : Incluye s (.hoja (s.en i)) :=
  fun _ h _ => h i

theorem parejaDe (s l r : Banco) (a : Incluye s l) (b : Incluye s r) :
    Incluye s (.rama l r) :=
  fun H h => acreditar (a H h) (b H h)

open Lean Elab Command
namespace Generar

def referencia (s : Expr) (α : Expr) (i c : Nat) : Paso :=
  let x := mkApp2 (mkConst ``Coleccion.hoja) α (mkRawNatLit c)
  ⟨x,mkApp2 (mkConst ``individual) s (mkRawNatLit i)⟩

def cosechar (s : Expr) (a b : Paso) : Paso :=
  ⟨mkApp3 (mkConst ``Coleccion.rama) (mkConst ``Nat) a.valor b.valor,
   mkApp5 (mkConst ``parejaDe) s a.valor b.valor a.demo b.demo⟩

def reorganizar (s : Expr) (dst : Name) (datos : Array Paso) (i n : Nat) : CoreM Paso := do
  if n<2 then return datos[i]!
  let k := n/2
  let a ← reorganizar s dst datos i k
  let b ← reorganizar s dst datos (i+k) (n-k)
  let z := cosechar s a b
  if 250≤n && n<500 then
    let nom := Name.num dst i
    addDecl (.thmDecl {name:=nom,levelParams:=[],type:=mkApp2 (mkConst ``Incluye) s z.valor,value:=z.demo})
    return ⟨z.valor,mkConst nom⟩
  return z
termination_by n
decreasing_by all_goals omega

def intercala (s t destino : Name) (camino archivo : String) : CoreM Unit := do
  let p ← leer camino do
    let n ← breve
    let mut p := #[]
    for _ in [:n] do p:=p.push (← breve)
    return p
  let d ← leer archivo do
    let n ← breve
    let mut v := #[]
    for i in [:n] do
      v := v.push (referencia (mkConst s) (mkConst ``Nat) p[i]! (← literalMascara))
    return v
  let z ← reorganizar (mkConst s) destino d 0 d.size
  addDecl (.thmDecl {name:=destino,levelParams:=[],type:=mkApp2 (mkConst ``Incluye) (mkConst s) (mkConst t),value:=z.demo})

elab "#trasladar " s:ident t:ident dst:ident p:str f:str : command => do
  let a ← liftCoreM (realizeGlobalConstNoOverloadWithInfo s)
  let b ← liftCoreM (realizeGlobalConstNoOverloadWithInfo t)
  let d := (← getCurrNamespace) ++ dst.getId
  liftCoreM (intercala a b d p.getString f.getString)

end Generar
end Particion592.Nucleo
