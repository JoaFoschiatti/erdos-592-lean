import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s22 : Sector := tomaSector% "datos/U-s22.sec"
private theorem s22f0 : s22.bien maestro := by decide +kernel
private theorem s22f1 : s22.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s22f2 : s22.busca maestro s22.grupo.t.a s22.grupo.d.a s22.grupo.a := by decide +kernel
private theorem s22f3 : s22.busca maestro s22.grupo.t.b s22.grupo.d.b s22.grupo.l := by decide +kernel
private theorem s22f4 : s22.busca maestro s22.grupo.t.c s22.grupo.d.c s22.grupo.c := by decide +kernel
private theorem s22f5 : enlaza maestro s22.grupo.t s22.grupo.d 1 s22.grupo.u := by decide +kernel
private theorem s22f6 : enlaza maestro s22.grupo.t s22.grupo.d 2 s22.grupo.v := by decide +kernel
private theorem s22f7 : enlaza maestro s22.grupo.t s22.grupo.d 3 s22.grupo.w := by decide +kernel
private theorem s22f8 : exporta maestro s22.grupo.k s22.grupo.t s22.grupo.p := by decide +kernel

private theorem control22 : Completa maestro s22 :=
  ⟨s22f0,s22f1,s22f2,s22f3,s22f4,s22f5,s22f6,s22f7,s22f8⟩

noncomputable def bloque22 : Lote := ⟨s22.grupo.k,s22.grupo.p⟩
theorem valida22 : Lote.vale maestro bloque22 := control22.serie
#print axioms valida22

end Particion592.Nucleo.Superior
