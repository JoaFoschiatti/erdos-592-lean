import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s41 : Sector := tomaSector% "datos/U-s41.sec"
private theorem s41f0 : s41.bien maestro := by decide +kernel
private theorem s41f1 : s41.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s41f2 : s41.busca maestro s41.grupo.t.a s41.grupo.d.a s41.grupo.a := by decide +kernel
private theorem s41f3 : s41.busca maestro s41.grupo.t.b s41.grupo.d.b s41.grupo.l := by decide +kernel
private theorem s41f4 : s41.busca maestro s41.grupo.t.c s41.grupo.d.c s41.grupo.c := by decide +kernel
private theorem s41f5 : enlaza maestro s41.grupo.t s41.grupo.d 1 s41.grupo.u := by decide +kernel
private theorem s41f6 : enlaza maestro s41.grupo.t s41.grupo.d 2 s41.grupo.v := by decide +kernel
private theorem s41f7 : enlaza maestro s41.grupo.t s41.grupo.d 3 s41.grupo.w := by decide +kernel
private theorem s41f8 : exporta maestro s41.grupo.k s41.grupo.t s41.grupo.p := by decide +kernel

private theorem control41 : Completa maestro s41 :=
  ⟨s41f0,s41f1,s41f2,s41f3,s41f4,s41f5,s41f6,s41f7,s41f8⟩

noncomputable def bloque41 : Lote := ⟨s41.grupo.k,s41.grupo.p⟩
theorem valida41 : Lote.vale maestro bloque41 := control41.serie
#print axioms valida41

end Particion592.Nucleo.Superior
