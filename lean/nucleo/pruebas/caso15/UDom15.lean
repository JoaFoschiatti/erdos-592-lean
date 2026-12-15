import ConCaso15
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista15 := tomaVentana% "datos/U-c15.ventana"
private noncomputable def moldes15 := tomaMoldes% "datos/U-c15.moldes"
private theorem fiel15 : Fidedigna vista15 Caso15.universal := fidedigna (by decide +kernel)
private theorem corte15 :
    probarDominio vista15 principal cortes Caso15.columnas moldes15 (campo Final.p.b 65) :=
  by decide +kernel

theorem cubre15 : Logrado maestro (campo Final.p.b 65) :=
  dominio_bien fiel15 vista_principal verificar_cortes corte15 Caso15.casoResuelto
#print axioms cubre15
end Particion592.Nucleo.Superior
