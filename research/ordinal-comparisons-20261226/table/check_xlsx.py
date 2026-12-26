"""Check saved OOXML structure and leading zeros. No workbook changes."""
from pathlib import Path
import zipfile,xml.etree.ElementTree as et
p=Path(__file__).resolve().parents[1]/'ORDINALS.xlsx'
ns='{http://schemas.openxmlformats.org/spreadsheetml/2006/main}'
with zipfile.ZipFile(p) as z:
    assert z.testzip() is None
    def part(f):return et.fromstring(z.read('xl/'+f+'.xml'))
    terms=[x.attrib['name'] for x in part('workbook').iter(ns+'sheet')]
    assert terms==['序数对照','低段原式','读表说明']
    sst=[''.join(t.itertext()) for t in part('sharedStrings')]
    def val(x):
        return sst[int(x.findtext(ns+'v'))] if x.get('t')=='s' else x.findtext(ns+'v')
    for k in (1,2,3):
        w=part(f'worksheets/sheet{k}')
        tags=[x.tag[len(ns):] for x in w]
        wanted=['sheetViews','sheetFormatPr','cols','sheetData','mergeCells','conditionalFormatting','dataValidations','hyperlinks','printOptions','pageMargins','pageSetup','drawing']
        t=[wanted.index(x) for x in tags if x in wanted]
        assert t==sorted(t)
        for tag in ['hyperlinks','printOptions','pageMargins','pageSetup']:
            assert tags.count(tag)<=1
        for view in w.iter(ns+'sheetView'):
            assert len(view.findall(ns+'pane'))<=1
        assert not [c for c in w.iter(ns+'c') if c.get('t')=='e']
        assert not list(w.iter(ns+'f'))
        cells={x.get('r'):val(x) for x in w.iter(ns+'c')}
        assert cells['B3']==terms[k-1]
        pns=[a.attrib for a in w.iter(ns+'pane')]
        print('tab',k,'panes',pns,'width',next(w.iter(ns+'col')).get('width'))
        if k==1:
            assert cells['E6']=='01' and cells['E19']=='0221'
            assert cells['E47']=='02' and cells['E54']=='030111'
            assert cells['E66']=='030'
            assert cells['E58']=='030120000'+'1'*11+'20030'
            assert cells['D47']=='()(1^(2,2)(2))'
            styles=part('styles')
            fnts=styles.find(ns+'fonts')
            fmts=styles.find(ns+'cellXfs')
            for c in w.iter(ns+'c'):
                if c.get('r') in ('D47','E54','B19','C12','B5'):
                    f=fnts[int(fmts[int(c.get('s','0'))].get('fontId','0'))]
                    assert float(f.find(ns+'sz').get('val'))==10
                    assert f.find(ns+'name').get('val')=='Helvetica Neue'
print(p.name,p.stat().st_size)
