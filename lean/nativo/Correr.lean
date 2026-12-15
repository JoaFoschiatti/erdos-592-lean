import Comprobar

/-!
# Ejecutar la función de verificación de las 46 879 entradas

El teorema de corrección se demuestra por separado en Comprobar.lean.
El programa no llama a ningún solucionador ni a otro verificador.
-/
open Particion592.Verificador

def main (args : List String) : IO UInt32 := do
  let [cab,perfiles,factores] := args |
    do IO.eprintln "Uso: comprobar dominios.txt perfiles.txt factores.txt"; return 1
  let d ← IO.FS.readFile cab
  let p ← IO.FS.readFile perfiles
  let f ← IO.FS.readFile factores
  IO.println "Comprobando la cobertura ternaria para D = 15"
  (← IO.getStdout).flush
  let resultado := comprobar 15 d p f
  IO.println s!"Particion592.Verificador.comprobar 15 dominios perfiles factores = {resultado}"
  return if resultado then 0 else 2
