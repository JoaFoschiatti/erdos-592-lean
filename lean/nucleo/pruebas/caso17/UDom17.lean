import ConCaso17
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista17 := tomaVentana% "datos/U-c17.ventana"
private noncomputable def moldes17 := tomaMoldes% "datos/U-c17.moldes"
private theorem fiel17 : Fidedigna vista17 Caso17.universal := fidedigna (by decide +kernel)
private theorem corte17 :
    probarDominio vista17 principal cortes Caso17.columnas moldes17 (campo Final.p.b 67) :=
  by decide +kernel

theorem cubre17 : Logrado maestro (campo Final.p.b 67) :=
  dominio_bien fiel17 vista_principal verificar_cortes corte17 Caso17.casoResuelto
#print axioms cubre17
end Particion592.Nucleo.Superior
