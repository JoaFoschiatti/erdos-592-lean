import ConCaso0
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista0 := tomaVentana% "datos/U-c0.ventana"
private noncomputable def moldes0 := tomaMoldes% "datos/U-c0.moldes"
private theorem fiel0 : Fidedigna vista0 Caso0.universal := fidedigna (by decide +kernel)
private theorem corte0 :
    probarDominio vista0 principal cortes Caso0.columnas moldes0 (campo Final.p.b 50) :=
  by decide +kernel

theorem cubre0 : Logrado maestro (campo Final.p.b 50) :=
  dominio_bien fiel0 vista_principal verificar_cortes corte0 Caso0.casoResuelto
#print axioms cubre0
end Particion592.Nucleo.Superior
