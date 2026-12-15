import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s31 : Sector := tomaSector% "datos/U-s31.sec"
private theorem s31f0 : s31.bien maestro := by decide +kernel
private theorem s31f1 : s31.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s31f2 : s31.busca maestro s31.grupo.t.a s31.grupo.d.a s31.grupo.a := by decide +kernel
private theorem s31f3 : s31.busca maestro s31.grupo.t.b s31.grupo.d.b s31.grupo.l := by decide +kernel
private theorem s31f4 : s31.busca maestro s31.grupo.t.c s31.grupo.d.c s31.grupo.c := by decide +kernel
private theorem s31f5 : enlaza maestro s31.grupo.t s31.grupo.d 1 s31.grupo.u := by decide +kernel
private theorem s31f6 : enlaza maestro s31.grupo.t s31.grupo.d 2 s31.grupo.v := by decide +kernel
private theorem s31f7 : enlaza maestro s31.grupo.t s31.grupo.d 3 s31.grupo.w := by decide +kernel
private theorem s31f8 : exporta maestro s31.grupo.k s31.grupo.t s31.grupo.p := by decide +kernel

private theorem control31 : Completa maestro s31 :=
  ⟨s31f0,s31f1,s31f2,s31f3,s31f4,s31f5,s31f6,s31f7,s31f8⟩

noncomputable def bloque31 : Lote := ⟨s31.grupo.k,s31.grupo.p⟩
theorem valida31 : Lote.vale maestro bloque31 := control31.serie
#print axioms valida31

end Particion592.Nucleo.Superior
