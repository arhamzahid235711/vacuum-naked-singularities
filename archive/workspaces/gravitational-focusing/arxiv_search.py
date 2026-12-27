import urllib.parse as up, urllib.request as ur,xml.etree.ElementTree as et, pathlib,sys, time
for req in sys.argv[1:]:
    key,q=req.split(':',1)
    data=up.urlencode(dict(search_query=q,max_results=300,sortBy='submittedDate',sortOrder='descending'))
    try:
        xml=ur.urlopen('https://export.arxiv.org/api/query?'+data,timeout=40).read()
        root=et.fromstring(xml)
    except Exception as e:
        print(key,e);continue
    src=pathlib.Path('sources')
    (src/(key+'.xml')).write_bytes(xml)
    with (src/(key+'.txt')).open('w') as f:
        for e in root.findall('{*}entry'):
            t=lambda name:' '.join(e.findtext('{*}'+name).split())
            a=', '.join(i.text for i in e.findall('{*}author/{*}name'))
            print(t('id').split('/abs/')[-1],t('title'), '—',a,file=f)
            print(t('summary'),file=f)
            print('',file=f)
    print(key,root.findtext('{*}totalResults'),flush=True)
    time.sleep(3)
