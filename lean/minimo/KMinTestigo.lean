import Lean
import KMinCubos

/-!
# Testigo de la cota inferior

Se lee un archivo de cinco planos, en orden de bits y bytes de menor a
mayor. El elaborador lo convierte en cinco numerales de Lean. Esos
numerales son solo datos candidatos. Su cálculo y su lectura no forman
parte de la base de confianza de la prueba.
-/
namespace Particion592.Reflejo.Minimo
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leerBytes (b : ByteArray) (i n : Nat) : Nat :=
  if n < 8 then
    (List.range n).foldr (fun j x => (x <<< 8) ||| b[i+j]!.toNat) 0
  else if n=8 then (b.extract i (i+8)).toUInt64LE!.toNat
  else
    let k := n/16*8 + (if n<16 then 8 else 0)
    leerBytes b i k ||| (leerBytes b (i+k) (n-k) <<< (8*k))
termination_by n
decreasing_by all_goals split <;> omega

elab "desdeBytes% " i:num : term => do
  let b ← IO.FS.readBinFile "potencial.bin"
  let len := b.size/5
  return mkRawNatLit (leerBytes b (i.getNat*len) len)

def ejemplo : List Nat := [
  1,2,1,2,2,1,1,2,2,1,2,1,1,2,1,2,1,1,1,3,1,1,1,2,1,1,1,2,2,1,
  1,1,1,2,1,1,2,2,1,1,2,1,1,1,3,1,2,1,3,1,1,1,2,1,1,2,1,2,1,1,
  3,1,1,1,3,1,1,1,2,1,1,2,1,1,1,1,2,1,1,1,2,1,1,2,1,1,1,2,1,1,
  1,3,1,2,1,1,1,3,1,1,1,2,1,1,2,1,2,1,1,2,1,1,1,3,1,2,1,1,1,3,
  1,1,2,1,2,3,1,1,1,2,1,1,1,3,1,1,2,1,2,1,1]

noncomputable def planos : List Nat :=
  [desdeBytes% 0,desdeBytes% 1,desdeBytes% 2,desdeBytes% 3,desdeBytes% 4]

noncomputable abbrev prueba := transicion (conBordes ejemplo) 291 9 planos

theorem inicialmente : lee 291 planos 0 0 0 = 18 := by decide +kernel
theorem finalmente : lee 291 planos 290 290 290 = 0 := by decide +kernel

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.inicialmente
