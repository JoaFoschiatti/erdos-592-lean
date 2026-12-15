import LeerEspejoK
import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg15extra : Nat := tomaNumero% "datos/P7-15.extra"
noncomputable def pg15M : Mundo := presenta baseL 15 pg15extra

private noncomputable def pg15G : Grupo := tomaGrupo% "datos/P7-15.serie"
private theorem pg15Gf0 : pg15G.t.bien pg15M.n pg15M.w := by decide +kernel
private theorem pg15Gf1 : buscar pg15M pg15G.b pg15G.mascara pg15G.t.a pg15G.d.a pg15G.a := by decide +kernel
private theorem pg15Gf2 : buscar pg15M pg15G.b pg15G.mascara pg15G.t.b pg15G.d.b pg15G.l := by decide +kernel
private theorem pg15Gf3 : buscar pg15M pg15G.b pg15G.mascara pg15G.t.c pg15G.d.c pg15G.c := by decide +kernel
private theorem pg15Gf4 : enlaza pg15M pg15G.t pg15G.d 1 pg15G.u := by decide +kernel
private theorem pg15Gf5 : enlaza pg15M pg15G.t pg15G.d 2 pg15G.v := by decide +kernel
private theorem pg15Gf6 : enlaza pg15M pg15G.t pg15G.d 3 pg15G.w := by decide +kernel
private theorem reglaspg15G : Reglas pg15M pg15G :=
  ⟨pg15Gf0,pg15Gf1,pg15Gf2,pg15Gf3,pg15Gf4,pg15Gf5,pg15Gf6⟩

private noncomputable def pg15F : Placa := tomaPlaca% "datos/P7-15.placa"
private theorem pg15Ff0 : pg15F.normal := by decide +kernel
private theorem pg15Ff1 : sinLetras pg15F.n pg15F.nodos := by decide +kernel
private theorem pg15Ff2 : pg15F.giros := by decide +kernel
private theorem pg15Ff3 : seguidas pg15F.m pg15F.nodos pg15F.cola pg15F.reforzar := by decide +kernel
private theorem pg15Ff4 : presenteEn pg15F.n pg15F.nodos pg15F.pago pg15F.acierto := by decide +kernel
private theorem pg15Ff5 : presenteEn pg15F.n pg15F.nodos pg15F.falta pg15F.fallo := by decide +kernel
private theorem pg15Ff6 : buscar pg15M pg15G.b pg15G.mascara pg15F.idiomas pg15F.destinos pg15F.busqueda := by decide +kernel
private theorem pg15Ff7 : saltos pg15M pg15F.n pg15F.nodos pg15F.falta pg15F.idiomas pg15F.destinos := by decide +kernel
private theorem pg15Ff8 : bordes pg15M.n pg15F.n pg15G.t pg15F.nodos pg15F.pago pg15F.cola := by decide +kernel
private theorem pg15Ff9 : pg15F.publica := by decide +kernel
private theorem listapg15F : Lista pg15M pg15G pg15F :=
  ⟨pg15Ff0,pg15Ff1,pg15Ff2,pg15Ff3,pg15Ff4,pg15Ff5,pg15Ff6,pg15Ff7,pg15Ff8,pg15Ff9⟩

private noncomputable def pg15T : TablaProducto := tomaProducto% "datos/P7-15.prod"
private theorem pg15Tf0 : pg15M.w=28 := by decide +kernel
private theorem pg15Tf1 : acaba pg15M.n pg15T.t := by decide +kernel
private theorem pg15Tf2 : registro pg15M.m pg15T.inicio.cant pg15T.t pg15T.inicio.datos := by decide +kernel
private theorem pg15Tf3 : indica pg15M.m pg15T.lista pg15T.inicio.control := by decide +kernel
private theorem pg15Tf4 : carga pg15M.m pg15T.lista pg15T.t pg15T.v pg15T.completar := by decide +kernel
private theorem pg15Tf5 : buscar pg15M pg15T.b pg15T.mascara pg15T.t.a pg15T.d.x pg15T.da := by decide +kernel
private theorem pg15Tf6 : buscar pg15M pg15T.b pg15T.mascara pg15T.t.b pg15T.d.y pg15T.db := by decide +kernel
private theorem pg15Tf7 : enLetra pg15M pg15T.t pg15T.d 1 pg15T.uno := by decide +kernel
private theorem pg15Tf8 : enLetra pg15M pg15T.t pg15T.d 2 pg15T.dos := by decide +kernel
private theorem pg15Tf9 : enLetra pg15M pg15T.t pg15T.d 3 pg15T.tres := by decide +kernel
private theorem pg15Tf10 : porTres pg15M pg15T.t pg15T.v pg15T.d pg15T.separador := by decide +kernel
private theorem prodpg15T : Probada pg15M pg15T :=
  ⟨pg15Tf0,pg15Tf1,pg15Tf2,pg15Tf3,pg15Tf4,pg15Tf5,pg15Tf6,pg15Tf7,pg15Tf8,pg15Tf9,pg15Tf10⟩

private noncomputable def pg15Z : Pliego := tomaPliego% "datos/P7-15.esp"
private theorem pg15If0 : cumpleCero pg15M.n pg15Z.x pg15Z.valor := by decide +kernel
private theorem pg15If1 : buscar pg15M 15 pg15G.mascara pg15Z.x.pred pg15Z.x.bruto pg15Z.x.direcciones := by decide +kernel
private theorem pg15If2 : verificarArco pg15M pg15Z.x pg15Z.y pg15Z.valor 1 pg15Z.d.a := by decide +kernel
private theorem pg15If3 : verificarArco pg15M pg15Z.x pg15Z.y pg15Z.valor 2 pg15Z.d.b := by decide +kernel
private theorem pg15If4 : verificarArco pg15M pg15Z.x pg15Z.y pg15Z.valor 3 pg15Z.d.c := by decide +kernel
private theorem pg15I : Movimientos pg15M 15 pg15G.mascara pg15Z.x pg15Z.y pg15Z.valor pg15Z.d :=
  ⟨pg15If0,pg15If1,pg15If2,pg15If3,pg15If4⟩
private theorem pg15Df0 : cumpleCero pg15M.n pg15Z.y pg15Z.valor := by decide +kernel
private theorem pg15Df1 : buscar pg15M 15 pg15G.mascara pg15Z.y.pred pg15Z.y.bruto pg15Z.y.direcciones := by decide +kernel
private theorem pg15Df2 : verificarArco pg15M pg15Z.y pg15Z.x pg15Z.valor 1 pg15Z.e.a := by decide +kernel
private theorem pg15Df3 : verificarArco pg15M pg15Z.y pg15Z.x pg15Z.valor 2 pg15Z.e.b := by decide +kernel
private theorem pg15Df4 : verificarArco pg15M pg15Z.y pg15Z.x pg15Z.valor 3 pg15Z.e.c := by decide +kernel
private theorem pg15D : Movimientos pg15M 15 pg15G.mascara pg15Z.y pg15Z.x pg15Z.valor pg15Z.e :=
  ⟨pg15Df0,pg15Df1,pg15Df2,pg15Df3,pg15Df4⟩

private theorem pg15par : sincronas pg15Z.d pg15Z.e := by decide +kernel
private theorem pg15letras : muestraE pg15M pg15Z.x pg15Z.y pg15Z.lenguas := by decide +kernel

private noncomputable def pg15espejos := pg15Z.lenguas
private theorem pg15gira {A : Mundo} (h : Coinciden pg15M A 15) :
    pg15espejos.fiel A :=
  pliego_bien (p:=pg15Z) pg15I pg15D (by decide +kernel) (by decide +kernel)
    pg15par pg15letras h

private noncomputable def pg15Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-15-0.ped"
private theorem okpg15Y0 : pg15Y0.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

private noncomputable def pg15Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-15-1.ped"
private theorem okpg15Y1 : pg15Y1.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

private noncomputable def pg15Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-15-2.ped"
private theorem okpg15Y2 : pg15Y2.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

private noncomputable def pg15Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-15-3.ped"
private theorem okpg15Y3 : pg15Y3.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

private noncomputable def pg15Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-15-4.ped"
private theorem okpg15Y4 : pg15Y4.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

private noncomputable def pg15Y5 : Coleccion Testigo := tomaTestigos% "datos/P7-15-5.ped"
private theorem okpg15Y5 : pg15Y5.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

private noncomputable def pg15Y6 : Coleccion Testigo := tomaTestigos% "datos/P7-15-6.ped"
private theorem okpg15Y6 : pg15Y6.todas
    (Testigo.ver columnas pg15F.carta pg15T.inicio pg15espejos) := by decide +kernel

noncomputable def pg15Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg15Y0) (Coleccion.rama (bancoP pg15Y1) (bancoP pg15Y2))) (Coleccion.rama (Coleccion.rama (bancoP pg15Y3) (bancoP pg15Y4)) (Coleccion.rama (bancoP pg15Y5) (bancoP pg15Y6))))

theorem pg15Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg15M A 15) :
    Acredita (Excepcion A columnas) pg15Banco := by
  have a := listapg15F.menu reglaspg15G (M:=A) h
  have u := prodpg15T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (pg15gira h) okpg15Y0) (acreditar (aceptaP z a u (pg15gira h) okpg15Y1) (aceptaP z a u (pg15gira h) okpg15Y2))) (acreditar (acreditar (aceptaP z a u (pg15gira h) okpg15Y3) (aceptaP z a u (pg15gira h) okpg15Y4)) (acreditar (aceptaP z a u (pg15gira h) okpg15Y5) (aceptaP z a u (pg15gira h) okpg15Y6))))

#print axioms pg15Verificado

end Particion592.Nucleo.Caso7
