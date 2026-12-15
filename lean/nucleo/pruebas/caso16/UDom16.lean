import ConCaso16
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista16 := tomaVentana% "datos/U-c16.ventana"
private noncomputable def moldes16 := tomaMoldes% "datos/U-c16.moldes"
private theorem fiel16 : Fidedigna vista16 Caso16.universal := fidedigna (by decide +kernel)
private theorem corte16 :
    probarDominio vista16 principal cortes Caso16.columnas moldes16 (campo Final.p.b 66) :=
  by decide +kernel

theorem cubre16 : Logrado maestro (campo Final.p.b 66) :=
  dominio_bien fiel16 vista_principal verificar_cortes corte16 Caso16.casoResuelto
#print axioms cubre16
end Particion592.Nucleo.Superior
