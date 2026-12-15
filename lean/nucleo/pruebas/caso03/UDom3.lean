import ConCaso3
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista3 := tomaVentana% "datos/U-c3.ventana"
private noncomputable def moldes3 := tomaMoldes% "datos/U-c3.moldes"
private theorem fiel3 : Fidedigna vista3 Caso3.universal := fidedigna (by decide +kernel)
private theorem corte3 :
    probarDominio vista3 principal cortes Caso3.columnas moldes3 (campo Final.p.b 53) :=
  by decide +kernel

theorem cubre3 : Logrado maestro (campo Final.p.b 53) :=
  dominio_bien fiel3 vista_principal verificar_cortes corte3 Caso3.casoResuelto
#print axioms cubre3
end Particion592.Nucleo.Superior
