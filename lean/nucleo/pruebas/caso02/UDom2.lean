import ConCaso2
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista2 := tomaVentana% "datos/U-c2.ventana"
private noncomputable def moldes2 := tomaMoldes% "datos/U-c2.moldes"
private theorem fiel2 : Fidedigna vista2 Caso2.universal := fidedigna (by decide +kernel)
private theorem corte2 :
    probarDominio vista2 principal cortes Caso2.columnas moldes2 (campo Final.p.b 52) :=
  by decide +kernel

theorem cubre2 : Logrado maestro (campo Final.p.b 52) :=
  dominio_bien fiel2 vista_principal verificar_cortes corte2 Caso2.casoResuelto
#print axioms cubre2
end Particion592.Nucleo.Superior
