import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s35 : Sector := tomaSector% "datos/U-s35.sec"
private theorem s35f0 : s35.bien maestro := by decide +kernel
private theorem s35f1 : s35.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s35f2 : s35.busca maestro s35.grupo.t.a s35.grupo.d.a s35.grupo.a := by decide +kernel
private theorem s35f3 : s35.busca maestro s35.grupo.t.b s35.grupo.d.b s35.grupo.l := by decide +kernel
private theorem s35f4 : s35.busca maestro s35.grupo.t.c s35.grupo.d.c s35.grupo.c := by decide +kernel
private theorem s35f5 : enlaza maestro s35.grupo.t s35.grupo.d 1 s35.grupo.u := by decide +kernel
private theorem s35f6 : enlaza maestro s35.grupo.t s35.grupo.d 2 s35.grupo.v := by decide +kernel
private theorem s35f7 : enlaza maestro s35.grupo.t s35.grupo.d 3 s35.grupo.w := by decide +kernel
private theorem s35f8 : exporta maestro s35.grupo.k s35.grupo.t s35.grupo.p := by decide +kernel

private theorem control35 : Completa maestro s35 :=
  ⟨s35f0,s35f1,s35f2,s35f3,s35f4,s35f5,s35f6,s35f7,s35f8⟩

noncomputable def bloque35 : Lote := ⟨s35.grupo.k,s35.grupo.p⟩
theorem valida35 : Lote.vale maestro bloque35 := control35.serie
#print axioms valida35

end Particion592.Nucleo.Superior
