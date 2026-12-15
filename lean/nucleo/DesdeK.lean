import ContratoK
open Lean Elab Term
namespace Particion592.Nucleo.Generar

def localesDesde : Entrada Expr := do
  let off ← breve
  let n ← breve
  let mut v := #[]
  let mut j := off
  for _ in [:n] do
    let k ← pqt
    let (r,t) ← texto
    v := v.push (mkApp3 (mkConst ``ReglaLocal.mk) (mkRawNatLit j) k t)
    j := j+(r-1)
  return arbol (mkConst ``ReglaLocal) v 0 n

elab "tomaTramo% " path:str : term => leer path.getString localesDesde
end Particion592.Nucleo.Generar
