import ConCaso8
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista8 := tomaVentana% "datos/U-c8.ventana"
private noncomputable def moldes8 := tomaMoldes% "datos/U-c8.moldes"
private theorem fiel8 : Fidedigna vista8 Caso8.universal := fidedigna (by decide +kernel)
private theorem corte8 :
    probarDominio vista8 principal cortes Caso8.columnas moldes8 (campo Final.p.b 58) :=
  by decide +kernel

theorem cubre8 : Logrado maestro (campo Final.p.b 58) :=
  dominio_bien fiel8 vista_principal verificar_cortes corte8 Caso8.casoResuelto
#print axioms cubre8
end Particion592.Nucleo.Superior
