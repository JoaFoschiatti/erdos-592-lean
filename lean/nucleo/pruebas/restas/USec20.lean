import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s20 : Sector := tomaSector% "datos/U-s20.sec"
private theorem s20f0 : s20.bien maestro := by decide +kernel
private theorem s20f1 : s20.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s20f2 : s20.busca maestro s20.grupo.t.a s20.grupo.d.a s20.grupo.a := by decide +kernel
private theorem s20f3 : s20.busca maestro s20.grupo.t.b s20.grupo.d.b s20.grupo.l := by decide +kernel
private theorem s20f4 : s20.busca maestro s20.grupo.t.c s20.grupo.d.c s20.grupo.c := by decide +kernel
private theorem s20f5 : enlaza maestro s20.grupo.t s20.grupo.d 1 s20.grupo.u := by decide +kernel
private theorem s20f6 : enlaza maestro s20.grupo.t s20.grupo.d 2 s20.grupo.v := by decide +kernel
private theorem s20f7 : enlaza maestro s20.grupo.t s20.grupo.d 3 s20.grupo.w := by decide +kernel
private theorem s20f8 : exporta maestro s20.grupo.k s20.grupo.t s20.grupo.p := by decide +kernel

private theorem control20 : Completa maestro s20 :=
  ⟨s20f0,s20f1,s20f2,s20f3,s20f4,s20f5,s20f6,s20f7,s20f8⟩

noncomputable def bloque20 : Lote := ⟨s20.grupo.k,s20.grupo.p⟩
theorem valida20 : Lote.vale maestro bloque20 := control20.serie
#print axioms valida20

end Particion592.Nucleo.Superior
