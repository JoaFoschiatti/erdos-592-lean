import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s53 : Sector := tomaSector% "datos/U-s53.sec"
private theorem s53f0 : s53.bien maestro := by decide +kernel
private theorem s53f1 : s53.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s53f2 : s53.busca maestro s53.grupo.t.a s53.grupo.d.a s53.grupo.a := by decide +kernel
private theorem s53f3 : s53.busca maestro s53.grupo.t.b s53.grupo.d.b s53.grupo.l := by decide +kernel
private theorem s53f4 : s53.busca maestro s53.grupo.t.c s53.grupo.d.c s53.grupo.c := by decide +kernel
private theorem s53f5 : enlaza maestro s53.grupo.t s53.grupo.d 1 s53.grupo.u := by decide +kernel
private theorem s53f6 : enlaza maestro s53.grupo.t s53.grupo.d 2 s53.grupo.v := by decide +kernel
private theorem s53f7 : enlaza maestro s53.grupo.t s53.grupo.d 3 s53.grupo.w := by decide +kernel
private theorem s53f8 : exporta maestro s53.grupo.k s53.grupo.t s53.grupo.p := by decide +kernel

private theorem control53 : Completa maestro s53 :=
  ⟨s53f0,s53f1,s53f2,s53f3,s53f4,s53f5,s53f6,s53f7,s53f8⟩

noncomputable def bloque53 : Lote := ⟨s53.grupo.k,s53.grupo.p⟩
theorem valida53 : Lote.vale maestro bloque53 := control53.serie
#print axioms valida53

end Particion592.Nucleo.Superior
