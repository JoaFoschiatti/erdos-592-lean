import ConCaso12
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista12 := tomaVentana% "datos/U-c12.ventana"
private noncomputable def moldes12 := tomaMoldes% "datos/U-c12.moldes"
private theorem fiel12 : Fidedigna vista12 Caso12.universal := fidedigna (by decide +kernel)
private theorem corte12 :
    probarDominio vista12 principal cortes Caso12.columnas moldes12 (campo Final.p.b 62) :=
  by decide +kernel

theorem cubre12 : Logrado maestro (campo Final.p.b 62) :=
  dominio_bien fiel12 vista_principal verificar_cortes corte12 Caso12.casoResuelto
#print axioms cubre12
end Particion592.Nucleo.Superior
